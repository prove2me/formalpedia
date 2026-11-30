-- Prove2me | Theorems.hex_0d.hex_16.Thm_QEC_Coding_BDL26IncomingRowsExecution_rowOutputQuery_cost_le
-- name    : QEC.Coding.BDL26IncomingRowsExecution.rowOutputQuery_cost_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-11T05:19:57.641268+00:00
-- url     : https://prove2.me/theorems/0d16fea6-a0fe-4edb-a374-f575b40acd52
-- title:
--   BDL26 Incoming Rows Execution: row Output Query cost le
-- statement:
--   The BDL26 Incoming Rows Execution construction uses the row Output Query cost le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RandomPerturbation/IncomingRowsExecution.lean#L651-L658
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RandomPerturbation/IncomingRowsExecution.lean#L651-L658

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

theorem QEC.Coding.BDL26IncomingRowsExecution.rowOutputQuery_cost_le (P : TannerSquarePresentation) (I : StateRows P)
    (lambda : ℝ) (R : StateRows P) :
    (rowOutputQuery P I lambda R).2 ≤ accessMultiplier I*(outputStateRowsQuery P (statePoints I) lambda R).2 := by sorry
