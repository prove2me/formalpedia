-- Prove2me | solution 1 for GlobalTheory.T.exists_coeff_hasSum_untiltFrobeniusCombination
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:09:18.014198+00:00
-- url     : https://prove2.me/submissions/b51a5a31-040f-4630-8297-7200a70ad7a0

import Mathlib
import Definitions.hex_a2.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCoeffHasSumUntiltFrobeniusCombination
import Definitions.hex_db.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ImportsAlt
import Definitions.hex_8d.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCoeffHasSumUntiltFrobeniusCombinationStatement
import Theorems.hex_9d.hex_8c.Thm_GlobalTheory_PSer_exists_coef_hasSum_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.Per GlobalTheory.PSer
open scoped Formalism.Per
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (h : ℕ) (μ : Fin h → ℂ_[l]), 1 ≤ h → μ ≠ 0 → ∃ m : ℤ → ℂ_[l], (∀ k, m k = (l : ℂ_[l]) * m (k + h)) ∧ (∃ k, m k ≠ 0) ∧ ∀ x : Fl l, ‖sh x‖ < 1 → HasSum (fun k : ℤ => m k * sh (pw k x)) (∑ i : Fin h, μ i * lam h i x) := by
  first | exact @GlobalTheory.PSer.exists_coef_hasSum_lam | exact GlobalTheory.PSer.exists_coef_hasSum_lam | (intros; apply GlobalTheory.PSer.exists_coef_hasSum_lam <;> assumption)
end _root_.GlobalTheory.T
