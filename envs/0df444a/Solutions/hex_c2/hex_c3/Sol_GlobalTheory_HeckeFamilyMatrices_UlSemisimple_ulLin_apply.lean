-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.UlSemisimple.ulLin_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:07:00.477031+00:00
-- url     : https://prove2.me/submissions/27586c04-bf3b-4232-8e35-d3682ac85d86

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_93.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeUlSqSubMemOldformsGamma1Statement
import Definitions.hex_52.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeUlSemisimpleOnLOldSpaceStatement
import Definitions.hex_ef.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlashSmulPos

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
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.UlSemisimple
namespace GlobalTheory.HeckeFamilyMatrices.UlSemisimple
theorem _root_.solution (k : ℤ) (l : ℕ) (hl : 0 < l) (F : ℍ → ℂ) : ulLin k l hl F = UlF k l F := rfl
end GlobalTheory.HeckeFamilyMatrices.UlSemisimple
