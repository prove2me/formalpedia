-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.SlPAct.polySlash_polySlash
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:08:19.026003+00:00
-- url     : https://prove2.me/submissions/a254a1cc-e10f-458e-b168-d82e66b64998

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_4b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PolyDegreeSlashActionRightActionProperties
import Theorems.hex_f1.hex_f3.Thm_GlobalTheory_HeckeFamilyMatrices_SlPAct_polySlash_apply
import Theorems.hex_06.hex_3f.Thm_GlobalTheory_HeckeFamilyMatrices_SlPAct_polySlash_rowA_pow_mul_rowB_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Matrix
open scoped MatrixGroups
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.SlPAct
namespace GlobalTheory.HeckeFamilyMatrices.SlPAct
theorem _root_.solution (w : ℕ) (g h : Matrix (Fin 2) (Fin 2) ℤ) (p : ℂ[X]) :
    slP w (g * h) p = slP w h (slP w g p) := by
  rw [polySlash_apply w g p, map_sum, polySlash_apply]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [map_smul]
  congr 1
  have := polySlash_rowA_pow_mul_rowB_pow g h i (w - i)
  rw [Nat.add_sub_cancel' hi'] at this
  exact this.symm
end GlobalTheory.HeckeFamilyMatrices.SlPAct
