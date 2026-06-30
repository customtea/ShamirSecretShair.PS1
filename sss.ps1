Add-Type -AssemblyName System.Numerics

# RFC 3526 1536-bit MODP Group の素数 p を取得するヘルパー
function Get-RFC3526Prime {
    $p_hex = "00FFFFFFFFFFFFFFFFC90FDAA22168C234C4C6628B80DC1CD129024E088A67CC74020BBEA63B139B22514A08798E3404DDEF9519B3CD3A431B302B0A6DF25F14374FE1356D6D51C245E485B576625E7EC6F44C42E9A637ED6B0BFF5CB6F406B7EDEE386BFB5A899FA5AE9F24117C4B1FE649286651ECE45B3DC2007CB8A163BF0598DA48361C55D39A69163FA8FD24CF5F83655D23DCA3AD961C62F356208552BB9ED529077096966D670C354E4ABC9804F1746C08CA237327FFFFFFFFFFFFFFFF"
    return [System.Numerics.BigInteger]::Parse($p_hex, [System.Globalization.NumberStyles]::HexNumber)
}

# 拡張ユークリッド互除法によるモジュラ逆数の計算
function Get-ModInverse([System.Numerics.BigInteger]$a, [System.Numerics.BigInteger]$m) {
    $t = [System.Numerics.BigInteger]::Zero
    $newt = [System.Numerics.BigInteger]::One
    $r = $m
    $newr = $a

    while ($newr -ne [System.Numerics.BigInteger]::Zero) {
        $quotient = [System.Numerics.BigInteger]::Divide($r, $newr)
        
        $tmp_t = $t ; $t = $newt ; $newt = $tmp_t - ($quotient * $newt)
        $tmp_r = $r ; $r = $newr ; $newr = $tmp_r - ($quotient * $newr)
    }

    if ($r -gt [System.Numerics.BigInteger]::One) { throw "逆元が存在しません（互いに素ではありません）。" }
    if ($t -lt [System.Numerics.BigInteger]::Zero) { $t = $t + $m }
    return $t
}

# 安全な乱数で巨大整数を生成 (0 < 乱数 < max)
function Get-RandomBigInteger([System.Numerics.BigInteger]$max) {
    # $rng = New-Object System.Security.Cryptography.RNGCryptoServiceProvider # Deprecated
    $rng = [System.Security.Cryptography.RandomNumberGenerator]::Create()
    $bytes = New-Object byte[] 192 # 1536 bits
    while ($true) {
        $rng.GetBytes($bytes)
        # 正の数として解釈させるため末尾に0x00を追加
        $bytesPlusZero = New-Object byte[] 193
        [System.Array]::Copy($bytes, $bytesPlusZero, 192)
        $bi = New-Object System.Numerics.BigInteger (,$bytesPlusZero)
        if ($bi -gt [System.Numerics.BigInteger]::Zero -and $bi -lt $max) {
            return $bi
        }
    }
}

# --- 秘密の分散 (New-Shamir) ---
function New-ShamirShare {
    param (
        [Parameter(Mandatory=$true)] [string]$Secret,
        [Parameter(Mandatory=$true)] [int]$Threshold, # 閾値（復元に必要な個数）
        [Parameter(Mandatory=$true)] [int]$Count  # 総シェア数
    )
    $t = $Threshold
    $n = $Count
    if ($t -gt $n) { throw "閾値 t は総シェア数 n 以下にしてください。" }
    if ($t -lt 2) { throw "閾値 t は 2 以上にしてください。" }

    $p = Get-RFC3526Prime

    # 文字列をUTF-8バイト配列に変換
    $secretBytes = [System.Text.Encoding]::UTF8.GetBytes($Secret)
    if ($secretBytes.Length -ge 191) { throw "秘密文字列が長すぎます（UTF-8で190バイト以下にしてください）。" }

    # BigIntegerに変換（正数化のため末尾に0x00を付与）
    $secretBytesPlusZero = New-Object byte[] ($secretBytes.Length + 1)
    [System.Array]::Copy($secretBytes, $secretBytesPlusZero, $secretBytes.Length)
    $S = New-Object System.Numerics.BigInteger (,$secretBytesPlusZero)

    # 多項式の係数を決定 (a_0 = S, a_1 ~ a_{t-1} はランダム)
    $coefficients = New-Object System.Numerics.BigInteger[] $t
    $coefficients[0] = $S
    for ($i = 1; $i -lt $t; $i++) {
        $coefficients[$i] = Get-RandomBigInteger $p
    }

    $shares = @()

    # 1 から n までの各 x について y = f(x) mod p を計算
    for ($x_val = 1; $x_val -le $n; $x_val++) {
        $x = New-Object System.Numerics.BigInteger $x_val
        
        # ホーナー法による多項式評価
        $y = $coefficients[$t - 1]
        for ($i = $t - 2; $i -ge 0; $i--) {
            $y = (($y * $x) + $coefficients[$i]) % $p
        }
        if ($y -lt [System.Numerics.BigInteger]::Zero) { $y += $p }

        # シェアのデータ構造: [1バイトのx] + [yのバイト配列]
        $y_bytes = $y.ToByteArray()
        $share_bytes = New-Object byte[] (1 + $y_bytes.Length)
        $share_bytes[0] = [byte]$x_val
        [System.Array]::Copy($y_bytes, 0, $share_bytes, 1, $y_bytes.Length)
        
        # Base64でエンコードして出力
        $shares += [System.Convert]::ToBase64String($share_bytes)
    }

    return $shares
}

# --- 秘密の復元 (Restore) ---
function Restore-ShamirSecret {
    param (
        [Parameter(Mandatory=$true)] [string[]]$Shares
    )

    $sharesCount = $Shares.Length
    if ($sharesCount -lt 2) { throw "復元には少なくとも2つ以上のシェアが必要です。" }

    $p = Get-RFC3526Prime
    $xValues = New-Object System.Numerics.BigInteger[] $sharesCount
    $yValues = New-Object System.Numerics.BigInteger[] $sharesCount

    # デコード処理
    for ($i = 0; $i -lt $sharesCount; $i++) {
        $share_bytes = [System.Convert]::FromBase64String($Shares[$i])
        $x_val = [int]$share_bytes[0]
        
        $y_bytes = New-Object byte[] ($share_bytes.Length - 1)
        [System.Array]::Copy($share_bytes, 1, $y_bytes, 0, $y_bytes.Length)
        
        $xValues[$i] = New-Object System.Numerics.BigInteger $x_val
        $yValues[$i] = New-Object System.Numerics.BigInteger (,$y_bytes)
    }

    # ラグランジュ補間による S = f(0) mod p の計算
    $secret = [System.Numerics.BigInteger]::Zero

    for ($i = 0; $i -lt $sharesCount; $i++) {
        $numerator = [System.Numerics.BigInteger]::One
        $denominator = [System.Numerics.BigInteger]::One
        
        for ($j = 0; $j -lt $sharesCount; $j++) {
            if ($i -eq $j) { continue }
            
            $xi = $xValues[$i]
            $xj = $xValues[$j]
            
            # 分子: * (-xj) -> (p - xj) mod p
            $numTerm = ($p - $xj) % $p
            $numerator = ($numerator * $numTerm) % $p
            
            # 分母: * (xi - xj)
            $denTerm = ($xi - $xj) % $p
            if ($denTerm -lt [System.Numerics.BigInteger]::Zero) { $denTerm += $p }
            $denominator = ($denominator * $denTerm) % $p
        }
        
        $denInverse = Get-ModInverse $denominator $p
        $lagrangeConstant = ($numerator * $denInverse) % $p
        
        $term = ($yValues[$i] * $lagrangeConstant) % $p
        $secret = ($secret + $term) % $p
    }

    $secret = ($secret + $p) % $p

    # バイト配列に戻してUTF-8文字列としてデコード (末尾のパディング0x00を除去)
    $resBytes = $secret.ToByteArray()
    $end = $resBytes.Length - 1
    while ($end -ge 0 -and $resBytes[$end] -eq 0) { $end-- }
    if ($end -lt 0) { return "" }
    
    $cleanBytes = New-Object byte[] ($end + 1)
    [System.Array]::Copy($resBytes, $cleanBytes, $cleanBytes.Length)
    
    return [System.Text.Encoding]::UTF8.GetString($cleanBytes)
}
