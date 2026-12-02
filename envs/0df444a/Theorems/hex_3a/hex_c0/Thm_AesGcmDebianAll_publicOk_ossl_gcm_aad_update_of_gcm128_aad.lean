-- Prove2me | Theorems.hex_3a.hex_c0.Thm_AesGcmDebianAll_publicOk_ossl_gcm_aad_update_of_gcm128_aad
-- name    : AesGcmDebianAll.publicOk_ossl_gcm_aad_update_of_gcm128_aad
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T01:41:21.536153+00:00
-- url     : https://prove2.me/theorems/3ac0b50e-66d6-5207-9e81-c21854880d5c
-- title:
--   If CRYPTO_gcm128_aad meets its contract for a representation Rep, so does ossl_gcm_aad_update, on every CPU
-- statement:
--   For every representation `Rep` of `GCM128_CONTEXT`: if `CRYPTO_gcm128_aad` meets `gcmAadSpec 64 Rep` then `ossl_gcm_aad_update(ctx, aad, aad_len)` meets `provAadSpec 80 (provRepOf Rep)`: on a CPU reporting FP and Advanced SIMD, from a context whose engine represents $\langle key, \mathrm{some}\ iv, A, \mathrm{none}\rangle$ and $a$ of $aad\_len$ bytes with $|A| + |a| \le 2^{61}$ (80-byte stack frame), it returns 1 with the engine representing $\langle key, \mathrm{some}\ iv, A \mathbin{+\!\!+} a, \mathrm{none}\rangle$. `publicOk` and `provRepOf` are as in `AesGcmDebianAll.publicOk_ossl_gcm_setiv_of_gcm128_setiv`. A step of the goal `AesGcmDebianAll.allCpuOk`.
-- source:
--   Debian OpenSSL 3.5.9-1~deb13u1 (arm64), libssl-dev_3.5.9-1~deb13u1_arm64.deb (https://deb.debian.org/debian/pool/main/o/openssl/libssl-dev_3.5.9-1~deb13u1_arm64.deb), libcrypto.a, function ossl_gcm_aad_update of the compiled object libcommon-lib-ciphercommon_gcm_hw.o

import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec

namespace AesGcmDebianAll

theorem publicOk_ossl_gcm_aad_update_of_gcm128_aad (Rep : GcmRep)
    (haad : publicOk "CRYPTO_gcm128_aad" (gcmAadSpec 64 Rep)) :
    publicOk "ossl_gcm_aad_update" (provAadSpec 80 (provRepOf Rep)) := by
  sorry

end AesGcmDebianAll
