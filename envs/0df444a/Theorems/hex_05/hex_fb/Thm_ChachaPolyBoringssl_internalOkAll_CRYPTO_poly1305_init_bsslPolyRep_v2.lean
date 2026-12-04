-- Prove2me | Theorems.hex_05.hex_fb.Thm_ChachaPolyBoringssl_internalOkAll_CRYPTO_poly1305_init_bsslPolyRep_v2
-- name    : ChachaPolyBoringssl.internalOkAll_CRYPTO_poly1305_init_bsslPolyRep_v2
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-04T16:24:21.509277+00:00
-- url     : https://prove2.me/theorems/05fb6b72-74ac-5b1c-97a9-4934fd5808bc
-- title:
--   BoringSSL ChaCha20-Poly1305 (18d1ab4f) on AArch64 — CRYPTO_poly1305_init sets up the representation predicate bsslPolyRep, second edition
-- statement:
--   `internalOkAll "CRYPTO_poly1305_init" (fun _ _ => polyInitSpec 0 bsslPolyRep)` states total correctness of `CRYPTO_poly1305_init(state, key)` in the AArch64 ChaCha20-Poly1305 library `ChachaPolyBoringssl.bsslAeadLib` (BoringSSL commit `18d1ab4f`). The contract is `ChachaPolyBoringsslV2.polyInitSpec`, with no stack frame, instantiated at the representation predicate `ChachaPolyBoringsslV2.bsslPolyRep` of the bundle `ChachaPolyBoringssl_PolyRepV2`. It holds on every CPU and for every environment with `EnvOk`. This is the second edition of the statement: its contracts and judgments are those of the bundle `ChachaPolyBoringssl_AeadSpecV2`, which replaced the deprecated first-edition bundle `ChachaPolyBoringssl_AeadSpec` (whose reliable environment was vacuous).
--
--   On entry, `x0 = state` owns 512 bytes and `x1 = key` holds 32 bytes, owned or read-only. The function returns with the key unchanged and 512 bytes $st'$ at `state` such that `bsslPolyRep state st' key []`.
--
--   With `ChachaPolyBoringssl.internalOkAll_CRYPTO_poly1305_update_bsslPolyRep_v2` and `ChachaPolyBoringssl.internalOkAll_CRYPTO_poly1305_finish_bsslPolyRep_v2` it gives `ChachaPolyBoringssl.exists_polyRep_internalOkAll_CRYPTO_poly1305_v2`, with `bsslPolyRep` as the witness.
-- source:
--   BoringSSL commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/poly1305/poly1305.cc lines 152-196 (CRYPTO_poly1305_init), compiled for AArch64 in the ChaCha20-Poly1305 library

import Definitions.hex_88.hex_d4.Def_ChachaPolyBoringssl_PolyRepV2

open ChachaPolyBoringsslV2

namespace ChachaPolyBoringssl

theorem internalOkAll_CRYPTO_poly1305_init_bsslPolyRep_v2 :
    internalOkAll "CRYPTO_poly1305_init" (fun _ _ => polyInitSpec 0 bsslPolyRep) := by
  sorry

end ChachaPolyBoringssl
