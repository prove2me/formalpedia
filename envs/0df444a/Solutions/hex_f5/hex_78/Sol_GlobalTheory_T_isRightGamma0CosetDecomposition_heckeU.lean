-- Prove2me | solution 1 for GlobalTheory.T.isRightGamma0CosetDecomposition_heckeU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:27:27.753561+00:00
-- url     : https://prove2.me/submissions/1eee72f0-1b49-41ee-bbe8-c2a52f2a61dd

import Mathlib
import Definitions.hex_32.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsRightGamma0CosetDecompositionHeckeU
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_8e.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsRightGamma0CosetDecompositionHeckeUStatement
import Theorems.hex_b4.hex_80.Thm_GlobalTheory_EisM_RightRepU_rrep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ L l : ℕ, 0 < L → l.Prime → l ∣ L → RRep L (DU L l) (fun j : Fin l => (repL L l (some j)).adjugate) := by
  first | exact @GlobalTheory.EisM.RightRepU.rrep | exact GlobalTheory.EisM.RightRepU.rrep | (intros; apply GlobalTheory.EisM.RightRepU.rrep <;> assumption)
end _root_.GlobalTheory.T
