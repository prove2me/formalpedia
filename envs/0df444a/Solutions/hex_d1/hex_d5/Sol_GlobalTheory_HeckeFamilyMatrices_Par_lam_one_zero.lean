-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.Par.lam_one_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:56:38.727348+00:00
-- url     : https://prove2.me/submissions/4c73ddb0-937c-4cda-8b86-f8691739288f

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_89.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerPeriodCocycleMemCocyclesAndEqStatement
import Definitions.hex_dc.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerIntegralFromISlashChangeOfVariablesStatement
import Definitions.hex_5c.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CuspidalOfEichlerPeriodSubConjMemCoboundaries
import Theorems.hex_3a.hex_c4.Thm_GlobalTheory_HeckeFamilyMatrices_Par_lam_apply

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
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.Par
namespace GlobalTheory.HeckeFamilyMatrices.Par
theorem _root_.solution (w : ℕ) (p : ℂ[X]) : lam w 1 0 p = p.coeff w := by
  rw [lam_apply, Finset.sum_eq_single w]
  · simp
  · intro b hb hbw
    have : w - b ≠ 0 := by have := Finset.mem_range.mp hb; omega
    simp [this]
  · simp
end GlobalTheory.HeckeFamilyMatrices.Par
