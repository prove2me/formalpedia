-- Prove2me | solution 1 for GlobalTheory.EichlerChangeGL.toGL_entry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:18:04.803546+00:00
-- url     : https://prove2.me/submissions/b3c75b31-c02b-4a91-a4c5-ba144ae2bfe9

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_07.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerIntegralFromISlashChangeOfVariables
import Definitions.hex_7c.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerIntegralChangeOfVariablesIntMatrixSlash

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
theorem _root_.solution (g : Matrix (Fin 2) (Fin 2) ℤ) (h : g.det ≠ 0) (i j : Fin 2) :
    (toGL g : GL (Fin 2) ℝ) i j = ((g i j : ℤ) : ℝ) := by
  unfold toGL; rw [dif_neg h]; rfl
end GlobalTheory.EichlerChangeGL
