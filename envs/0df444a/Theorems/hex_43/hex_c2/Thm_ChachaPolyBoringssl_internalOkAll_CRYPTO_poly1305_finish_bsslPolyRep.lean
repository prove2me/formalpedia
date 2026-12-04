-- Prove2me | Theorems.hex_43.hex_c2.Thm_ChachaPolyBoringssl_internalOkAll_CRYPTO_poly1305_finish_bsslPolyRep
-- name    : ChachaPolyBoringssl.internalOkAll_CRYPTO_poly1305_finish_bsslPolyRep
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-04T12:02:24.025664+00:00
-- url     : https://prove2.me/theorems/43c23e1a-d46e-5aa6-9cd0-5b0335e00580
-- title:
--   BoringSSL ChaCha20-Poly1305 (18d1ab4f) on AArch64 — CRYPTO_poly1305_finish computes the Poly1305 MAC from the representation predicate bsslPolyRep
-- statement:
--   `internalOkAll "CRYPTO_poly1305_finish" (fun _ _ => polyFinishSpec (fr "CRYPTO_poly1305_finish") bsslPolyRep)` states total correctness of `CRYPTO_poly1305_finish(state, mac)` in the AArch64 ChaCha20-Poly1305 library `ChachaPolyBoringssl.bsslAeadLib` (BoringSSL commit `18d1ab4f`). The contract is `ChachaPolyBoringssl.polyFinishSpec` with its stack frame of 4176 bytes: the function's own 32 bytes and the block routine's 4144. It is instantiated at the representation predicate `ChachaPolyBoringssl.bsslPolyRep` of the bundle `ChachaPolyBoringssl_PolyRep`, and holds on every CPU and for every environment with `EnvOk`.
--
--   On entry, `x0 = state` owns 512 bytes $st$ with `bsslPolyRep state st key m`, and `x1 = mac` owns 16 bytes. The function returns with `Poly1305Boringssl.poly1305Mac m key` (RFC 8439's Poly1305 tag of $m$ under $key$) at `mac`, and some 512 bytes at `state`.
--
--   With `ChachaPolyBoringssl.internalOkAll_CRYPTO_poly1305_init_bsslPolyRep` and `ChachaPolyBoringssl.internalOkAll_CRYPTO_poly1305_update_bsslPolyRep` it gives `ChachaPolyBoringssl.exists_polyRep_internalOkAll_CRYPTO_poly1305`.
-- source:
--   BoringSSL commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/poly1305/poly1305.cc lines 247-332 (CRYPTO_poly1305_finish), compiled for AArch64 in the ChaCha20-Poly1305 library

import Definitions.hex_c1.hex_40.Def_ChachaPolyBoringssl_PolyRep

namespace ChachaPolyBoringssl

theorem internalOkAll_CRYPTO_poly1305_finish_bsslPolyRep :
    internalOkAll "CRYPTO_poly1305_finish"
      (fun _ _ => polyFinishSpec (fr "CRYPTO_poly1305_finish") bsslPolyRep) := by
  sorry

end ChachaPolyBoringssl
