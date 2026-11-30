-- Prove2me | Theorems.hex_3b.hex_8e.Thm_AesGcmDebian_publicOk_ossl_gcm_aad_update_of_gcm128_aad
-- name    : AesGcmDebian.publicOk_ossl_gcm_aad_update_of_gcm128_aad
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-28T22:36:24.33997+00:00
-- url     : https://prove2.me/theorems/3b8e71dd-d0f8-51dc-b957-a767cd7aec1c
-- title:
--   If CRYPTO_gcm128_aad meets its contract, so does ossl_gcm_aad_update
-- statement:
--   For every representation `Rep`: if `CRYPTO_gcm128_aad` meets `gcmAadSpec Rep`, then `ossl_gcm_aad_update(ctx, aad, aad_len)` meets `provAadSpec (provRepOf Rep)`: from an engine representing key, IV, AAD $A$ and no ciphertext, with $aad\_len$ bytes $a$ and $|A| + |a| \le 2^{61}$, it returns $1$ with the engine representing AAD $A \mathbin{+\!\!+} a$. `publicOk` means: the name is an exported symbol of `opensslDebianAesGcmLib`, and for every placement and hook table with `EnvOk`, the placed function meets the contract (total correctness, callee-saved registers and stack pointer restored, only the contract's footprint touched), with the library's data objects lent to the call; `internalOk` is the same for a local (non-exported) symbol (bundle `AesGcmDebian_Spec`). `provRepOf Rep` represents the provider's engine bytes by the `GCM128_CONTEXT` representation `Rep` at offset 248, the AES key schedule of the key at offset 704 and a counter-mode routine pointer at offset 696. This is a step of the goal `AesGcmDebian.publicOk_ossl_prov_aes_hw_gcm_and_exists_provOk_v2`.
-- source:
--   Debian OpenSSL 3.5.9-1~deb13u1 (arm64), libssl-dev_3.5.9-1~deb13u1_arm64.deb (https://deb.debian.org/debian/pool/main/o/openssl/libssl-dev_3.5.9-1~deb13u1_arm64.deb), libcrypto.a, function ossl_gcm_aad_update of the compiled object libcommon-lib-ciphercommon_gcm_hw.o

import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec

namespace AesGcmDebian

theorem publicOk_ossl_gcm_aad_update_of_gcm128_aad (Rep : GcmRep)
    (haad : publicOk "CRYPTO_gcm128_aad" (gcmAadSpec Rep)) :
    publicOk "ossl_gcm_aad_update" (provAadSpec (provRepOf Rep)) := by
  sorry

end AesGcmDebian
