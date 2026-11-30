-- Prove2me | Theorems.hex_26.hex_bc.Thm_GlobalTheory_EisM_RightRepU_adj_repL
-- name    : GlobalTheory.EisM.RightRepU.adj_repL
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:51:44.107845+00:00
-- url     : https://prove2.me/theorems/26bcd811-c02c-529e-a69b-42a05a335bee
-- title:
--   Right Rep U: adj rep L
-- statement:
--   The Right Rep U construction uses the adj rep L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsRightGamma0CosetDecompositionHeckeU.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsRightGamma0CosetDecompositionHeckeU.lean#L9-L11

import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_32.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsRightGamma0CosetDecompositionHeckeU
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
open GlobalTheory GlobalTheory.EisM GlobalTheory.EisM.RightRepU

theorem GlobalTheory.EisM.RightRepU.adj_repL (L l : ℕ) (j : Fin l) :
    (repL L l (some j)).adjugate = !![(1:ℤ), 0; -((L:ℤ) * ((j:ℕ):ℤ)), (l:ℤ)] := by sorry
