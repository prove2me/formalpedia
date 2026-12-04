-- Prove2me | Theorems.hex_12.hex_10.Thm_ChachaPolyBoringssl_internalOkAll_CRYPTO_poly1305_init_bsslPolyRep
-- name    : ChachaPolyBoringssl.internalOkAll_CRYPTO_poly1305_init_bsslPolyRep
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-04T12:02:28.533843+00:00
-- url     : https://prove2.me/theorems/1210ff04-1c52-568f-8cac-aa8ed9bfca87
-- title:
--   BoringSSL ChaCha20-Poly1305 (18d1ab4f) on AArch64 — CRYPTO_poly1305_init sets up the representation predicate bsslPolyRep
-- statement:
--   `internalOkAll "CRYPTO_poly1305_init" (fun _ _ => polyInitSpec 0 bsslPolyRep)` states total correctness of `CRYPTO_poly1305_init(state, key)` in the AArch64 ChaCha20-Poly1305 library `ChachaPolyBoringssl.bsslAeadLib` (BoringSSL commit `18d1ab4f`). The contract is `ChachaPolyBoringssl.polyInitSpec`, with no stack frame, instantiated at the representation predicate `ChachaPolyBoringssl.bsslPolyRep` of the bundle `ChachaPolyBoringssl_PolyRep`. It holds on every CPU and for every environment with `EnvOk`.
--
--   On entry, `x0 = state` owns 512 bytes and `x1 = key` holds 32 bytes, owned or read-only. The function returns with the key unchanged and 512 bytes $st'$ at `state` such that `bsslPolyRep state st' key []`.
--
--   With `ChachaPolyBoringssl.internalOkAll_CRYPTO_poly1305_update_bsslPolyRep` and `ChachaPolyBoringssl.internalOkAll_CRYPTO_poly1305_finish_bsslPolyRep` it gives `ChachaPolyBoringssl.exists_polyRep_internalOkAll_CRYPTO_poly1305`, with `bsslPolyRep` as the witness.
-- source:
--   BoringSSL commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/poly1305/poly1305.cc lines 152-196 (CRYPTO_poly1305_init), compiled for AArch64 in the ChaCha20-Poly1305 library

import Definitions.hex_c1.hex_40.Def_ChachaPolyBoringssl_PolyRep

namespace ChachaPolyBoringssl

theorem internalOkAll_CRYPTO_poly1305_init_bsslPolyRep :
    internalOkAll "CRYPTO_poly1305_init" (fun _ _ => polyInitSpec 0 bsslPolyRep) := by
  sorry

end ChachaPolyBoringssl
