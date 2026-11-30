-- Prove2me | Theorems.hex_09.hex_2c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_StepThree_OnW_proof_46b512c3d2e2
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_StepThree_OnW_proof_46b512c3d2e2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T06:39:55.160075+00:00
-- url     : https://prove2.me/theorems/092ced51-090b-412c-8eaa-81477ff2869f
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Step Three On W proof 46b512c3d2e2: P2 M Ground Theory Heights  Heights Kleiman Step Three On W proof 46b512c3d2e2
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Step Three On W proof 46b512c3d2e2 construction uses the P2 M Ground Theory Heights  Heights Kleiman Step Three On W proof 46b512c3d2e2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PStepThreeOnW.lean#L14-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PStepThreeOnW.lean#L14-L27

import Mathlib
import Definitions.hex_6f.hex_21.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_StatementsStepThreeOnWLift
import Definitions.hex_b4.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_StatementsStepThreeOnWGen
import Definitions.hex_9f.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PStepThreeOnW
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial
noncomputable section
universe u w

theorem P2M_GroundTheory_Heights__Heights_Kleiman_StepThree_OnW_proof_46b512c3d2e2 (hL : StepThree.OnW.Lift.Statement.{u, w})
    (hG : StepThree.OnW.Gen.Statement.{u, w}) : StepThree.OnW.Statement.{u, w} := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«StepThree».«OnW».«proof» := P2M_GroundTheory_Heights__Heights_Kleiman_StepThree_OnW_proof_46b512c3d2e2
