-- Prove2me | solution 1 for GlobalTheory.T.cuspForms_eq_zero_of_period_sub_conj_coboundary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:06:25.69634+00:00
-- url     : https://prove2.me/submissions/d62f617f-d584-40cd-a18a-29639f432e47

import Mathlib
import Definitions.hex_e8.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CuspFormsEqZeroOfPeriodSubConjCoboundary
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_52.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CuspFormsEqZeroOfPeriodSubConjCoboundaryStatement
import Theorems.hex_60.hex_40.Thm_GlobalTheory_HeckeFamilyMatrices_Positivity_eq_zero_of_per_sub_cj_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (N : ℕ) (Γ : Subgroup SL(2, ℤ)) (k : ℕ), 5 ≤ N → Γ ≤ CongruenceSubgroup.Gamma1 N → Γ.FiniteIndex → 3 ≤ k → ∀ (f h : CuspForm Γ (k : ℤ)), per Γ (k - 2) ⇑f - cj (per Γ (k - 2) ⇑h) ∈ B1 Γ (k - 2) → f = 0 ∧ h = 0 := by
  first | exact @GlobalTheory.HeckeFamilyMatrices.Positivity.eq_zero_of_per_sub_cj_mem | exact GlobalTheory.HeckeFamilyMatrices.Positivity.eq_zero_of_per_sub_cj_mem | (intros; apply GlobalTheory.HeckeFamilyMatrices.Positivity.eq_zero_of_per_sub_cj_mem <;> assumption)
end _root_.GlobalTheory.T
