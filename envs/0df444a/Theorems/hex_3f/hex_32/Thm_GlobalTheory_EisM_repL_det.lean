-- Prove2me | Theorems.hex_3f.hex_32.Thm_GlobalTheory_EisM_repL_det
-- name    : GlobalTheory.EisM.repL_det
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:51:59.707161+00:00
-- url     : https://prove2.me/theorems/3f32ed25-3894-5845-9143-7fa5da625acc
-- title:
--   Eis M: rep L det
-- statement:
--   The Eis M construction uses the rep L det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsLeftGamma0CosetDecompositionHeckeRepLowerLevel.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsLeftGamma0CosetDecompositionHeckeRepLowerLevel.lean#L9-L10

import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_de.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLeftGamma0CosetDecompositionHeckeRepLowerLevel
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
open GlobalTheory GlobalTheory.EisM

theorem GlobalTheory.EisM.repL_det (L q : ℕ) (i : Option (Fin q)) : (repL L q i).det = q := by sorry
