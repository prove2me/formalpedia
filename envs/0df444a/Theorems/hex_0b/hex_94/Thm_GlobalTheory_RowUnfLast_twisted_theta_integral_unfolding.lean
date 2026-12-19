-- Prove2me | Theorems.hex_0b.hex_94.Thm_GlobalTheory_RowUnfLast_twisted_theta_integral_unfolding
-- name    : GlobalTheory.RowUnfLast.twisted_theta_integral_unfolding
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T06:03:12.458346+00:00
-- url     : https://prove2.me/theorems/0b94b1c6-25a2-5fbf-8f72-8dd477c6c527
-- title:
--   Row Unf Last: twisted theta integral unfolding
-- statement:
--   The Row Unf Last construction uses the twisted theta integral unfolding property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/TwistedThetaIntegralUnfolding.lean#L10-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/TwistedThetaIntegralUnfolding.lean#L10-L30

import Definitions.hex_53.hex_bf.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_DiscreteSpectrumResidualClassification
import Definitions.hex_f1.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnfoldingOfCuspidalLifts
import Definitions.hex_cb.hex_fc.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_BernsteinUnitaryProductIrreducible
import Definitions.hex_aa.hex_40.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_TwistedIterateEventuallyLarge
import Definitions.hex_3c.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnfoldingOfCuspidalLiftsStatement
import Definitions.hex_6e.hex_da.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_TwistedThetaIntegralUnfolding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.RowClaim GlobalTheory.RowVal GlobalTheory.RowReal
open GlobalTheory GlobalTheory.RowUnfLast

theorem GlobalTheory.RowUnfLast.twisted_theta_integral_unfolding : _root_.GlobalTheory.FunPr.ThetaLocalInputs → GlobalTheory.IndefiniteRowSideFullHecke.CuspAlongSmoothLifts.LiftsCuspidal → SumOKK → StepUnfold := by sorry
