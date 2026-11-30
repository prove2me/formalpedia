-- Prove2me | Theorems.hex_18.hex_09.Thm_AesGcmDebian_gcm_init_ok
-- name    : AesGcmDebian.gcm_init_ok
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-28T21:17:06.753792+00:00
-- url     : https://prove2.me/theorems/18092802-3bca-46b4-9acd-5837797bb99a
-- title:
--   CRYPTO_gcm128_init leaves a context representing the keyed state
-- statement:
--   `CRYPTO_gcm128_init(ctx, key, block)` of Debian's AArch64 `gcm128.o` meets `gcmInitSpec gcmRep`: from 448 owned bytes at `ctx`, an `AES_KEY` of $key$, `block` the address of `aes_v8_encrypt`, a capability word with `CapOk` and a 4144-byte stack frame, it returns with the context representing the state holding only the key. `publicOk` means: the name is an exported symbol of `opensslDebianAesGcmLib`, and for every placement and hook table with `EnvOk`, the placed function meets the contract (total correctness, callee-saved registers and stack pointer restored, only the contract's footprint touched), with the library's data objects lent to the call (bundle `AesGcmDebian_Spec`). The context representation is `gcmRep` (bundle `AesGcmDebian_GcmRep`).
-- source:
--   Debian OpenSSL 3.5.9-1~deb13u1 (arm64), libssl-dev_3.5.9-1~deb13u1_arm64.deb (https://deb.debian.org/debian/pool/main/o/openssl/libssl-dev_3.5.9-1~deb13u1_arm64.deb), libcrypto.a, function CRYPTO_gcm128_init of the compiled object libcrypto-lib-gcm128.o

import Definitions.hex_4a.hex_3d.Def_AesGcmDebian_GcmRep

namespace AesGcmDebian

theorem gcm_init_ok :
    publicOk "CRYPTO_gcm128_init" (gcmInitSpec gcmRep) := by
  sorry

end AesGcmDebian
