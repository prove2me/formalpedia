-- Prove2me | Theorems.hex_3c.hex_dc.Thm_AesGcmDebianAll_gmult4Ref_table4_eq_mul
-- name    : AesGcmDebianAll.gmult4Ref_table4_eq_mul
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T00:21:42.430472+00:00
-- url     : https://prove2.me/theorems/3cdc80de-2fce-5626-aef7-767f850bc32c
-- title:
--   gcm128.c, gcm_gmult_4bit — the 4-bit table method computes the GHASH product X • H
-- statement:
--   For every hash subkey $H$ and every 16-byte block $xi$, `gmult4Ref (table4 H) xi = mul (blockOfBytes xi) H` (bundle `AesGcmDebianAll_Math`). `table4 H i` is the block $P_i \bullet H$ split into 64-bit halves, $P_i$ the block whose first four bits are those of $i$. `gmult4Ref` is `gcm_gmult_4bit` written as a function: $Z$ starts as the entry for the low nibble of byte 15; then for the high nibble of byte 15, the low and high nibbles of byte 14, and so on to the high nibble of byte 0, `shoupStep` shifts $Z$ right by four bits, XORs `rem_4bit` of the four bits shifted out into the high half, and XORs the entry for the nibble; the result is $Z.hi \| Z.lo$.
-- source:
--   OpenSSL 3.5.9 (https://github.com/openssl/openssl/tree/openssl-3.5.9), crypto/modes/gcm128.c lines 161–244 (rem_4bit, gcm_gmult_4bit), against M. Dworkin, Recommendation for Block Cipher Modes of Operation: Galois/Counter Mode (GCM) and GMAC, NIST SP 800-38D, November 2007 (https://doi.org/10.6028/NIST.SP.800-38D), §6.3

import Definitions.hex_6f.hex_9e.Def_AesGcmDebianAll_Math

namespace AesGcmDebianAll

theorem gmult4Ref_table4_eq_mul (H : BitVec 128) (xi : List (BitVec 8)) (hxi : xi.length = 16) :
    gmult4Ref (table4 H) xi = AesGcmDebian.Sp80038D.mul (AesGcmDebian.Sp80038D.blockOfBytes xi) H := by
  sorry

end AesGcmDebianAll
