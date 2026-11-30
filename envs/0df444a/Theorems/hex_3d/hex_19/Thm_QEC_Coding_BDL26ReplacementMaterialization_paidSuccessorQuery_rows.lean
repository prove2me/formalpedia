-- Prove2me | Theorems.hex_3d.hex_19.Thm_QEC_Coding_BDL26ReplacementMaterialization_paidSuccessorQuery_rows
-- name    : QEC.Coding.BDL26ReplacementMaterialization.paidSuccessorQuery_rows
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-11T03:15:43.394241+00:00
-- url     : https://prove2.me/theorems/3d1953b9-d589-4cf1-85a3-1ea7742c1dfa
-- title:
--   BDL26 Replacement Materialization: paid Successor Query rows
-- statement:
--   The BDL26 Replacement Materialization construction uses the paid Successor Query rows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RandomPerturbation/ReplacementMaterialization.lean#L555-L559
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RandomPerturbation/ReplacementMaterialization.lean#L555-L559

import Definitions.hex_1a.hex_a3.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_FiniteExperimentCost
import Definitions.hex_51.hex_9c.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_CountableExperimentGeometry
import Definitions.hex_76.hex_29.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_ReplacementMaterialization
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26ReplacementMaterialization
open Classical MeasureTheory
open BDL26FiniteTannerSquare BDL26DecodingGraph BDL26ReplacementEmbedding
open BDL26RXLocalReplacement BDL26RandomPerturbation BDL26FiniteEmbeddingExperiment
open BDL26RandomPhysicalLocality BDL26BoundedValence BDL26TannerLocalRegularity
open QEC.Coding.ProbabilisticConstruction.SphericalCap
open QEC.Coding.ProbabilisticConstruction.Resampling
open scoped ENNReal BigOperators

theorem QEC.Coding.BDL26ReplacementMaterialization.paidSuccessorQuery_rows {L : ℝ} (p : GeometricParameters L) (n : ℕ)
    (J : StageMaps p n) (T : StageTables p n) :
    (paidSuccessorQuery p n J T).1 =
      (vertexInputList (StagePresentation p (n+1))).map (fun v => (v,physicalSuccessorOutput p n J T v)) := by sorry
