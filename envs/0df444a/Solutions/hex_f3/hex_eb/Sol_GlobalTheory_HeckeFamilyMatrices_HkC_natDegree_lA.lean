-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.HkC.natDegree_lA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:14:36.407176+00:00
-- url     : https://prove2.me/submissions/f7cbbc15-5b2b-47ef-a67f-a7e81ed148a9

import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_44.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorOnCocycleMapsCocycleCoboundaryConj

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
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.HkC
namespace GlobalTheory.HeckeFamilyMatrices.HkC
theorem _root_.solution (g : Matrix (Fin 2) (Fin 2) ℤ) : (lA g).natDegree ≤ 1 := natDegree_linear_le
end GlobalTheory.HeckeFamilyMatrices.HkC
