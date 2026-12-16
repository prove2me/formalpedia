-- Prove2me | Theorems.hex_2c.hex_c2.Thm_GlobalTheory_CovTop_covering_gram_matrix_of_local_traces_alt
-- name    : GlobalTheory.CovTop.covering_gram_matrix_of_local_traces_alt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T19:57:40.018561+00:00
-- url     : https://prove2.me/theorems/2cc26f0e-2227-5793-96c3-e546a1b0340a
-- title:
--   Cov Top: covering gram matrix of local traces alt
-- statement:
--   The Cov Top construction uses the covering gram matrix of local traces alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/CoveringGramMatrixOfLocalTraces.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/CoveringGramMatrixOfLocalTraces.lean#L17-L20

import Definitions.hex_0b.hex_e3.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_CoveringGramMatrixOfLocalTraces
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_76.hex_a8.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_LiftLambdaBound
import Definitions.hex_e2.hex_0b.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_HasGramAtStatement
import Definitions.hex_4e.hex_17.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_Realised
import Definitions.hex_7c.hex_44.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_LatAllFgAtStatement
import Definitions.hex_6a.hex_b7.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_LatGoodNeBotAtStatement
import Definitions.hex_13.hex_3a.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_GoodWAtStatement
import Definitions.hex_2e.hex_33.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CoveringGramMatrixOfLocalTraces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open GlobalTheory.CovTop GlobalTheory.BigTop
open GlobalTheory GlobalTheory.CovTop

theorem GlobalTheory.CovTop.covering_gram_matrix_of_local_traces_alt (_h : _root_.GlobalTheory.CovTop.PublishedHodgeBundleTheorems) : _root_.GlobalTheory.CovTop.GramCondition := by sorry
