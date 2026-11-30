-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.CosetReps.cancel_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:30:16.622881+00:00
-- url     : https://prove2.me/submissions/91fa6436-3063-4829-add0-f1a6787409bf

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_38.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeDoubleCosetRepsGammaOneGammaZeroLevel
import Theorems.hex_2e.hex_2a.Thm_P2M_GlobalTheory_HeckeFamilyMatrices_CosetReps_mat_mul__335920cdf740
import Theorems.hex_48.hex_fd.Thm_P2M_GlobalTheory_HeckeFamilyMatrices_CosetReps_mat_one__b680915e0103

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
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.CosetReps
open Matrix
namespace GlobalTheory.HeckeFamilyMatrices.CosetReps
theorem _root_.solution (g g' : SL(2, ℤ)) {X Y : Matrix (Fin 2) (Fin 2) ℤ} (h : mat g * X = mat g' * Y) :
    X = mat (g⁻¹ * g') * Y := by
  rw [mat_mul', Matrix.mul_assoc, ← h, ← Matrix.mul_assoc, ← mat_mul', inv_mul_cancel, mat_one', Matrix.one_mul]
end GlobalTheory.HeckeFamilyMatrices.CosetReps
