-- Prove2me | Theorems.hex_0e.hex_d9.Thm_QEC_Coding_BDL26IncomingRowsExecution_rowMasterCandidateQuery_cost
-- name    : QEC.Coding.BDL26IncomingRowsExecution.rowMasterCandidateQuery_cost
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-11T07:21:07.370554+00:00
-- url     : https://prove2.me/theorems/0ed93c71-b870-42c8-ad21-20c57d0d12fc
-- title:
--   BDL26 Incoming Rows Execution: row Master Candidate Query cost
-- statement:
--   The BDL26 Incoming Rows Execution construction uses the row Master Candidate Query cost property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RandomPerturbation/IncomingRowsExecution.lean#L1438-L1441
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RandomPerturbation/IncomingRowsExecution.lean#L1438-L1441

import Definitions.hex_1a.hex_a3.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_FiniteExperimentCost
import Definitions.hex_51.hex_9c.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_CountableExperimentGeometry
import Definitions.hex_77.hex_42.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_IncomingRowsExecution
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26IncomingRowsExecution
open Classical MeasureTheory
open BDL26FiniteTannerSquare BDL26DecodingGraph BDL26ReplacementEmbedding
open BDL26RandomPerturbation BDL26FiniteEmbeddingExperiment
open BDL26BoundedValence BDL26TannerLocalRegularity
open BDL26RandomPhysicalLocality
open QEC.Coding.ProbabilisticConstruction
open QEC.Coding.ProbabilisticConstruction.SphericalCap
open QEC.Coding.ProbabilisticConstruction.Resampling
open scoped ENNReal BigOperators
attribute [local instance] BDL26RandomPerturbation.countedLabelListMeasurable
  BDL26RandomPerturbation.countedLabelListSingleton

theorem QEC.Coding.BDL26IncomingRowsExecution.rowMasterCandidateQuery_cost (P : TannerSquarePresentation) (I : StateRows P)
    (r : ℝ) (L : List (Triangle P)) : (rowMasterCandidateQuery P I r L).2=
      (countedMasterCandidateQuery P (statePoints I) r L).2+eligibilityExtra P I L := by sorry
