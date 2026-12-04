-- Prove2me | solution 1 for ChachaPolyBoringssl.exists_polyRep_internalOkAll_CRYPTO_poly1305
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-04T13:12:30.797481+00:00
-- url     : https://prove2.me/submissions/6c339f91-38da-4763-bff8-bbabe9ce8503

import Theorems.hex_12.hex_10.Thm_ChachaPolyBoringssl_internalOkAll_CRYPTO_poly1305_init_bsslPolyRep
import Theorems.hex_77.hex_2b.Thm_ChachaPolyBoringssl_internalOkAll_CRYPTO_poly1305_update_bsslPolyRep
import Theorems.hex_43.hex_c2.Thm_ChachaPolyBoringssl_internalOkAll_CRYPTO_poly1305_finish_bsslPolyRep

open ChachaPolyBoringssl

theorem solution :
    ∃ Rep : PolyRep,
      internalOkAll "CRYPTO_poly1305_init" (fun _ _ => polyInitSpec 0 Rep) ∧
      internalOkAll "CRYPTO_poly1305_update" (fun _ _ => polyUpdateSpec (fr "CRYPTO_poly1305_update") Rep) ∧
      internalOkAll "CRYPTO_poly1305_finish" (fun _ _ => polyFinishSpec (fr "CRYPTO_poly1305_finish") Rep) :=
  ⟨bsslPolyRep, internalOkAll_CRYPTO_poly1305_init_bsslPolyRep,
    internalOkAll_CRYPTO_poly1305_update_bsslPolyRep, internalOkAll_CRYPTO_poly1305_finish_bsslPolyRep⟩
