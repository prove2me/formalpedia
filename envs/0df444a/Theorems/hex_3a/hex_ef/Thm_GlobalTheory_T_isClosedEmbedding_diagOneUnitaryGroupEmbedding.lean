-- Prove2me | Theorems.hex_3a.hex_ef.Thm_GlobalTheory_T_isClosedEmbedding_diagOneUnitaryGroupEmbedding
-- name    : GlobalTheory.T.isClosedEmbedding_diagOneUnitaryGroupEmbedding
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T12:34:00.793057+00:00
-- url     : https://prove2.me/theorems/3aefc600-703e-5cff-9a2f-190de85b6032
-- title:
--   T: is Closed Embedding diag One Unitary Group Embedding
-- statement:
--   The T construction uses the is Closed Embedding diag One Unitary Group Embedding property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsClosedEmbeddingDiagOneUnitaryGroupEmbeddingStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsClosedEmbeddingDiagOneUnitaryGroupEmbeddingStatement.lean#L6-L7

import Mathlib
import Definitions.hex_ac.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsClosedEmbeddingDiagOneUnitaryGroupEmbedding
import Definitions.hex_58.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FullToGlIsSelfAdjoint
import Definitions.hex_50.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsClosedEmbeddingDiagOneUnitaryGroupEmbeddingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.JR Matrix MeasureTheory Filter Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isClosedEmbedding_diagOneUnitaryGroupEmbedding : ∀ (r : ℕ) (E : Type) [NormedField E] [StarRing E] [ContinuousStar E], Topology.IsClosedEmbedding (GlobalTheory.JR.Step.uEmb r E) := by sorry
