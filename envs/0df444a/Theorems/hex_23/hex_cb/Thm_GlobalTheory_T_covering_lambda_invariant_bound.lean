-- Prove2me | Theorems.hex_23.hex_cb.Thm_GlobalTheory_T_covering_lambda_invariant_bound
-- name    : GlobalTheory.T.covering_lambda_invariant_bound
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T03:34:57.336497+00:00
-- url     : https://prove2.me/theorems/23cb0555-ac94-56e9-b798-733e5e96b669
-- title:
--   T: covering lambda invariant bound
-- statement:
--   The T construction uses the covering lambda invariant bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/HodgeBundleWeights/CoveringLambdaInvariantBound.lean#L41-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/HodgeBundleWeights/CoveringLambdaInvariantBound.lean#L41-L42

import Definitions.hex_44.hex_9e.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_TamagawaNumberSpecialUnitary
import Definitions.hex_30.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LambdaBoundFromMeasure
import Definitions.hex_a2.hex_09.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_ToKnownTheoremsOf
import Definitions.hex_f2.hex_88.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_IntegralCuspSlopePowerBound
import Definitions.hex_71.hex_be.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_TamagawaPeterssonLambdaSqNonneg
import Definitions.hex_47.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LambdaBoundFromMeasureStatement
import Definitions.hex_fc.hex_69.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_CoveringLambdaInvariantBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CovTop GlobalTheory.BigTop
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.covering_lambda_invariant_bound : _root_.GlobalTheory.CovTop.PublishedHodgeBundleTheorems → Gram → Meas → abelian₂ := by sorry
