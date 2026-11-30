-- Prove2me | solution 1 for GlobalTheory.EichlerChangeGL.coe_toGL_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:46:15.007136+00:00
-- url     : https://prove2.me/submissions/120a53af-25de-41e2-b8e0-67cc71cffee6

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_07.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerIntegralFromISlashChangeOfVariables
import Definitions.hex_7c.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerIntegralChangeOfVariablesIntMatrixSlash
import Theorems.hex_cf.hex_2f.Thm_GlobalTheory_EichlerChangeGL_toGL_entry
import Theorems.hex_b8.hex_e8.Thm_GlobalTheory_EichlerChangeGL_toGL_det_pos
import Theorems.hex_8b.hex_b3.Thm_GlobalTheory_EichlerChangeGL_denom_toGL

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
noncomputable section
open GlobalTheory GlobalTheory.EichlerChangeGL
open GlobalTheory.EichlerChange
namespace GlobalTheory.EichlerChangeGL
theorem _root_.solution (g : Matrix (Fin 2) (Fin 2) ℤ) (h : 0 < g.det) (τ : ℍ) :
    ((toGL g • τ : ℍ) : ℂ) = (((g 0 0 : ℤ) : ℂ) * τ + ((g 0 1 : ℤ) : ℂ)) /
      (((g 1 0 : ℤ) : ℂ) * τ + ((g 1 1 : ℤ) : ℂ)) := by
  rw [coe_smul_of_det_pos (toGL_det_pos g h), denom_toGL g h.ne', num, toGL_entry g h.ne',
    toGL_entry g h.ne']
  simp
end GlobalTheory.EichlerChangeGL
