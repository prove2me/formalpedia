-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.CobDim.upU_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:22:08.704138+00:00
-- url     : https://prove2.me/submissions/75a78e1d-54c6-4c9d-a766-ce52e784a881

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_9d.hex_34.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankEichlerShimuraCoboundariesOfGammaLe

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
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.CobDim
namespace GlobalTheory.HeckeFamilyMatrices.CobDim
theorem _root_.solution (M : ℕ) : upU M ∈ CongruenceSubgroup.Gamma M := by
  rw [CongruenceSubgroup.Gamma_mem]
  simp [upU]
end GlobalTheory.HeckeFamilyMatrices.CobDim
