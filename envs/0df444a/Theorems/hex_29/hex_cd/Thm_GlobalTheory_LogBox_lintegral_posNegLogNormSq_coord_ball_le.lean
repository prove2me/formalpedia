-- Prove2me | Theorems.hex_29.hex_cd.Thm_GlobalTheory_LogBox_lintegral_posNegLogNormSq_coord_ball_le
-- name    : GlobalTheory.LogBox.lintegral_posNegLogNormSq_coord_ball_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:46:03.665684+00:00
-- url     : https://prove2.me/theorems/29cd0221-6ae3-56ee-ac10-633ae6d0b45d
-- title:
--   Log Box: lintegral pos Neg Log Norm Sq coord ball le
-- statement:
--   The Log Box construction uses the lintegral pos Neg Log Norm Sq coord ball le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralNegLogBallBound.lean#L10-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralNegLogBallBound.lean#L10-L81

import Mathlib
import Definitions.hex_f5.hex_ca.Def_ReciprocityTheory_L2DbarEstimates_IsLocalHomeomorph
import Definitions.hex_96.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogSingularityBallIntegralBound
import Definitions.hex_13.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegrableMonomialMulConjComplexGaussian
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Definitions.hex_b3.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralNegLogBallBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.LogBox

theorem GlobalTheory.LogBox.lintegral_posNegLogNormSq_coord_ball_le :
    ∀ {d : ℕ} (a : ReciprocityTheory.L2DbarEstimates.V d) (r : ℝ) (i : Fin d), 0 < r → r ≤ 1 →
      ∫⁻ w in Metric.ball a r, ENNReal.ofReal (max 0 (-Real.log (‖w i‖ ^ 2))) ≤
        ENNReal.ofReal ((Real.pi * r ^ 2) ^ d * (1 - 2 * Real.log (r ^ 2))) := by sorry
