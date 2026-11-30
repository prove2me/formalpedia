-- Prove2me | Theorems.hex_09.hex_31.Thm_GlobalTheory_T_isLeftGamma0CosetDecomposition_heckeRepLowerLevel
-- name    : GlobalTheory.T.isLeftGamma0CosetDecomposition_heckeRepLowerLevel
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:09:06.67795+00:00
-- url     : https://prove2.me/theorems/09317dc1-b550-5f81-ad2e-33dacdd5a24b
-- title:
--   T: is Left Gamma0 Coset Decomposition hecke Rep Lower Level
-- statement:
--   The T construction uses the is Left Gamma0 Coset Decomposition hecke Rep Lower Level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsLeftGamma0CosetDecompositionHeckeRepLowerLevelStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsLeftGamma0CosetDecompositionHeckeRepLowerLevelStatement.lean#L9-L10

import Mathlib
import Definitions.hex_de.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLeftGamma0CosetDecompositionHeckeRepLowerLevel
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_70.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLeftGamma0CosetDecompositionHeckeRepLowerLevelStatement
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

theorem GlobalTheory.T.isLeftGamma0CosetDecomposition_heckeRepLowerLevel : ∀ L q : ℕ, q.Prime → ¬ q ∣ L → LRep L (DT L q) (repL L q) := by sorry
