-- Prove2me | solution 1 for GlobalTheory.LogUIntg.logPolynomialDefectDivisible_C_mul_X_zero_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:36:50.032371+00:00
-- url     : https://prove2.me/submissions/ae2aa287-e9b9-487c-8e37-31164fba7c77

import Mathlib
import Definitions.hex_11.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AevalLogDefect
import Definitions.hex_5a.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FactorialTruncatedLogAdditivityDefectCoeffDvd
import Theorems.hex_28.hex_d0.Thm_GlobalTheory_LogUIntg_monomial_two_eq
import Theorems.hex_c5.hex_30.Thm_GlobalTheory_LogUIntg_good_atom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LogU MvPolynomial Finset
open GlobalTheory GlobalTheory.LogUIntg
namespace GlobalTheory.LogUIntg
theorem _root_.solution (n K : ℕ) (hK1 : 1 ≤ K) (hKn : K ≤ n) :
    Good n (C ((n.factorial / K : ℕ) : ℤ) * (X 0 : MvPolynomial (Fin 2) ℤ) ^ K) := by
  have h := good_atom n K 0 K hK1 hKn (by omega) (by omega)
  rw [monomial_two_eq] at h
  simpa using h
end GlobalTheory.LogUIntg
