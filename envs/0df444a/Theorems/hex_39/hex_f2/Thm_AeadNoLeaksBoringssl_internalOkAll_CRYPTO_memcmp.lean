-- Prove2me | Theorems.hex_39.hex_f2.Thm_AeadNoLeaksBoringssl_internalOkAll_CRYPTO_memcmp
-- name    : AeadNoLeaksBoringssl.internalOkAll_CRYPTO_memcmp
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-11T00:20:55.24567+00:00
-- url     : https://prove2.me/theorems/39f2c2cf-67cc-58de-8709-92705821e3af
-- title:
--   mem.h, CRYPTO_memcmp — reads its two buffers, trace unchanged
-- statement:
--   `internalOkAll "CRYPTO_memcmp" (fun _ _ => memcmpSpec.keepsTrace)` (bundle `ChachaPolyBoringssl_AeadSpecV2`), with no bound on addresses: `CRYPTO_memcmp(a, b, len)` returns 0 exactly when the `len` bytes at `a` and `b` are equal; it uses no stack.
--
--   `keepsTrace` (bundle `Libc_AllocLog`) adds one clause to the postcondition: the execution trace on return is the trace on entry, so the function makes no allocation. Otherwise the contract is the one of the ChaCha20-Poly1305 mission, under this mission's environment condition `EnvOk` (bundle `AeadNoLeaksBoringssl_Spec`).
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/mem.cc: CRYPTO_memcmp

import Definitions.hex_46.hex_11.Def_AeadNoLeaksBoringssl_Spec

open AeadNoLeaksBoringssl
open ChachaPolyBoringsslV2 (memcmpSpec)

theorem AeadNoLeaksBoringssl.internalOkAll_CRYPTO_memcmp :
    internalOkAll "CRYPTO_memcmp" (fun _ _ => memcmpSpec.keepsTrace) := by
  sorry
