-- Prove2me | Theorems.hex_1e.hex_a3.Thm_P2M_GlobalTheory_JR_Step_OrbULift_isClosed_unitaryGroup__3f0f457d66ed
-- name    : P2M_GlobalTheory_JR_Step_OrbULift_isClosed_unitaryGroup__3f0f457d66ed
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:12:46.7025+00:00
-- url     : https://prove2.me/theorems/1ea3785b-512b-5876-a484-9e3773ad0c62
-- title:
--   P2 M Global Theory JR Step Orb ULift is Closed unitary Group  3f0f457d66ed: P2 M Global Theory JR Step Orb ULift is Closed unitary Group  3f0f457d66ed
-- statement:
--   The P2 M Global Theory JR Step Orb ULift is Closed unitary Group  3f0f457d66ed construction uses the P2 M Global Theory JR Step Orb ULift is Closed unitary Group  3f0f457d66ed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnitaryOrbitalIntegralLiftLastBasisReduce.lean#L69-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnitaryOrbitalIntegralLiftLastBasisReduce.lean#L69-L74

import Mathlib
import Definitions.hex_58.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FullToGlIsSelfAdjoint
import Definitions.hex_0c.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralSumIndicatorTranslate
import Definitions.hex_c6.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryGroupPositiveCharacterTrivialAndUnimodulaStatement
import Definitions.hex_6d.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryActHermitianBlockDiagOneLiftLastBasisStatement
import Definitions.hex_77.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitIndicatorHermitianBlockLiftLastBasisOfNormLeStatement
import Definitions.hex_c1.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryActLiftHermitianBlockMemIntegralUnitaryMuStatement
import Definitions.hex_fc.hex_35.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCompactUnitariesIntegralOrbitOfHankelDetNeStatement
import Definitions.hex_50.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsClosedEmbeddingDiagOneUnitaryGroupEmbeddingStatement
import Definitions.hex_9a.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryOrbitalIntegralLiftLastBasisReduce
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.JR Matrix MeasureTheory Filter Topology
open GlobalTheory GlobalTheory.JR GlobalTheory.JR.Step GlobalTheory.JR.Step.OrbULift
variable {E : Type} [NormedField E]
variable [StarRing E]

theorem P2M_GlobalTheory_JR_Step_OrbULift_isClosed_unitaryGroup__3f0f457d66ed {n : ℕ} [ContinuousStar E] :
    IsClosed (Matrix.unitaryGroup (Fin n) E : Set (Matrix (Fin n) (Fin n) E)) := by sorry

alias «GlobalTheory».«JR».«Step».«OrbULift».«isClosed_unitaryGroup'» := P2M_GlobalTheory_JR_Step_OrbULift_isClosed_unitaryGroup__3f0f457d66ed
