-- Prove2me | Theorems.hex_2e.hex_43.Thm_AesGcmDebianAll_tEncrypt_eq_encrypt
-- name    : AesGcmDebianAll.tEncrypt_eq_encrypt
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T00:19:35.82116+00:00
-- url     : https://prove2.me/theorems/2e4388c2-e4ff-5cc3-bdd4-2b57ad7409e9
-- title:
--   aes_core.c, AES_encrypt — the T-table rounds compute FIPS 197's Cipher()
-- statement:
--   For every key $key$ of 16, 24 or 32 bytes and every 16-byte block $inp$, `tEncrypt key inp = Fips197.encrypt key inp` (bundle `AesGcmDebianAll_Math`). `tEncrypt` is `AES_encrypt`'s T-table computation written as a function: the four big-endian words of $inp$ XOR the first four round-key words `rkWord key 0..3` (bytes of FIPS 197's expanded key, most significant first); then $Nr - 1$ rounds `tRound`, each word $t_j = $ `te0`$[s_j \gg 24] \oplus$ `te1`$[(s_{j+1} \gg 16) \mathbin{\&} \mathtt{0xff}] \oplus$ `te2`$[(s_{j+2} \gg 8) \mathbin{\&} \mathtt{0xff}] \oplus$ `te3`$[s_{j+3} \mathbin{\&} \mathtt{0xff}] \oplus k_j$ with round $r$'s key words `rkWord key (4r..4r+3)`; then the last round `tLast`, which masks one byte from each of `te2`, `te3`, `te0`, `te1`; the words stored most significant byte first. The tables are defined from the S-box: `te0`$[x] = (\{02\}S, S, S, \{03\}S)$ for $S = $ `sbox x`, and `te1`, `te2`, `te3` its byte rotations.
-- source:
--   OpenSSL 3.5.9 (https://github.com/openssl/openssl/tree/openssl-3.5.9), crypto/aes/aes_core.c lines 3173–3300 (AES_encrypt, the T-table rounds), against NIST, Advanced Encryption Standard (AES), FIPS 197, updated May 9, 2023 (https://doi.org/10.6028/NIST.FIPS.197-upd1), §5.1

import Definitions.hex_6f.hex_9e.Def_AesGcmDebianAll_Math

namespace AesGcmDebianAll

theorem tEncrypt_eq_encrypt (key inp : List (BitVec 8)) (hkey : AesGcmDebian.Fips197.KeyLenOk key.length)
    (hinp : inp.length = 16) :
    tEncrypt key inp = AesGcmDebian.Fips197.encrypt key inp := by
  sorry

end AesGcmDebianAll
