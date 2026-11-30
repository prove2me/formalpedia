-- Prove2me | Theorems.hex_0e.hex_35.Thm_GlobalTheory_T_etaleHermitianPair_eventually_isUnit_continuousAt_inverse
-- name    : GlobalTheory.T.etaleHermitianPair_eventually_isUnit_continuousAt_inverse
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-24T20:33:04.701234+00:00
-- url     : https://prove2.me/theorems/0e35a807-5149-428b-b34f-702cf820b660
-- title:
--   T: etale Hermitian Pair eventually is Unit continuous At inverse
-- statement:
--   The T construction uses the etale Hermitian Pair eventually is Unit continuous At inverse property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EtaleHermitianPairEventuallyIsUnitContinuousAtInStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EtaleHermitianPairEventuallyIsUnitContinuousAtInStatement.lean#L6-L7

import Mathlib
import Definitions.hex_89.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaleHermitianPairEventuallyIsUnitContinuousAtIn
import Definitions.hex_5f.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsTestRep
import Definitions.hex_f5.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaleHermitianPairEventuallyIsUnitContinuousAtInStatement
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

theorem GlobalTheory.T.etaleHermitianPair_eventually_isUnit_continuousAt_inverse : ∀ (F E : Type) [NontriviallyNormedField F] [NontriviallyNormedField E] [NormedAlgebra F E] [StarRing E] (A : Et F E), (∀ᶠ a in 𝓝 (1 : A.K), IsUnit a) ∧ ContinuousAt Ring.inverse (1 : A.K) := by sorry
