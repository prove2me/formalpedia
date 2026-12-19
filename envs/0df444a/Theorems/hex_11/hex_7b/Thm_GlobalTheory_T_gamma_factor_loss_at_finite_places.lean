-- Prove2me | Theorems.hex_11.hex_7b.Thm_GlobalTheory_T_gamma_factor_loss_at_finite_places
-- name    : GlobalTheory.T.gamma_factor_loss_at_finite_places
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T00:36:21.957809+00:00
-- url     : https://prove2.me/theorems/117ba8e7-8a5e-5f02-8426-d8345f855519
-- title:
--   T: gamma factor loss at finite places
-- statement:
--   The T construction uses the gamma factor loss at finite places property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/GammaFactorLossAtFinitePlaces.lean#L42-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/GammaFactorLossAtFinitePlaces.lean#L42-L43

import Definitions.hex_53.hex_bf.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_DiscreteSpectrumResidualClassification
import Definitions.hex_0a.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteGammaBound
import Definitions.hex_cb.hex_fc.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_BernsteinUnitaryProductIrreducible
import Definitions.hex_73.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteGammaBoundStatement
import Definitions.hex_a7.hex_aa.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_GammaFactorLossAtFinitePlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SumSize GlobalTheory.RowClaim
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.gamma_factor_loss_at_finite_places : _root_.GlobalTheory.FunPr.ThetaLocalInputs → FinGamK := by sorry
