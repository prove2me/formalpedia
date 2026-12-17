-- Prove2me | solution 1 for GlobalTheory.T.alternating_functional_low_degree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T13:50:11.038661+00:00
-- url     : https://prove2.me/submissions/831144af-c929-401d-82fa-c13b20d4382c

import Mathlib
import Definitions.hex_d7.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingFunctionalLowDegree
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_16.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OddHarmZero
import Definitions.hex_cb.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingFunctionalLowDegreeStatement
import Theorems.hex_f0.hex_7c.Thm_GlobalTheory_AltLowDeg_alt_eq_zero_of_lt
import Theorems.hex_ac.hex_27.Thm_GlobalTheory_Chow_IsBlockHomogeneous_rename
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CovTest GlobalTheory.ArInt GlobalTheory.BlockPoint
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n : ℕ) (ψ : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ), (∀ (σ : Equiv.Perm (Fin n)) (P : MvPolynomial (Fin n) ℝ), ψ (MvPolynomial.rename σ P) = ((Equiv.Perm.sign σ : ℤ) : ℝ) * ψ P) → ∀ (P : MvPolynomial (Fin n) ℝ) (d : ℕ), P.IsHomogeneous d → d < ∑ i : Fin n, (i : ℕ) → ψ P = 0 := by
  first | exact @GlobalTheory.AltLowDeg.alt_eq_zero_of_lt | exact GlobalTheory.AltLowDeg.alt_eq_zero_of_lt | (intros; apply GlobalTheory.AltLowDeg.alt_eq_zero_of_lt <;> assumption)
end _root_.GlobalTheory.T
