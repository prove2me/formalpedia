-- Prove2me | Theorems.hex_29.hex_c5.Thm_GlobalTheory_T_tower_of_theta_matching_lNe
-- name    : GlobalTheory.T.tower_of_theta_matching_lNe
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-19T04:21:56.328567+00:00
-- url     : https://prove2.me/theorems/29c55b15-1054-5bd0-848a-d505ff3fd2fc
-- title:
--   T: tower of theta matching l Ne
-- statement:
--   The T construction uses the tower of theta matching l Ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/TowerOfThetaMatching.lean#L111-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/TowerOfThetaMatching.lean#L111-L112

import Definitions.hex_53.hex_bf.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_DiscreteSpectrumResidualClassification
import Definitions.hex_7a.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TowerOfThetaMatching
import Definitions.hex_cb.hex_fc.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_BernsteinUnitaryProductIrreducible
import Definitions.hex_31.hex_3b.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_WittTowerTopStageThetaNormFormula
import Definitions.hex_ce.hex_a2.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_ThetaTowerStageNormFactorization
import Definitions.hex_b8.hex_79.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_WittTowerNormStepOfSmallRank
import Definitions.hex_b6.hex_92.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_WittTowerNormStepOfLargeRank
import Definitions.hex_76.hex_da.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_WittTowerConstantRatioEqBottom
import Definitions.hex_a4.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TowerOfThetaMatchingStatement
import Definitions.hex_07.hex_52.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_TowerOfThetaMatching
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SqTop

theorem GlobalTheory.T.tower_of_theta_matching_lNe : _root_.GlobalTheory.FunPr.ThetaLocalInputs → GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.ThetaIntegralsAgree → GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.LocalMatching → LNe → Tower := by sorry
