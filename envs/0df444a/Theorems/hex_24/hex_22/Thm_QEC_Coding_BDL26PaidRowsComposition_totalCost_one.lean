-- Prove2me | Theorems.hex_24.hex_22.Thm_QEC_Coding_BDL26PaidRowsComposition_totalCost_one
-- name    : QEC.Coding.BDL26PaidRowsComposition.totalCost_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-11T07:35:33.970642+00:00
-- url     : https://prove2.me/theorems/24222fad-091b-411d-8169-8a0a055e8abb
-- title:
--   BDL26 Paid Rows Composition: total Cost one
-- statement:
--   The BDL26 Paid Rows Composition construction uses the total Cost one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RandomPerturbation/PaidRowsComposition.lean#L195-L199
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RandomPerturbation/PaidRowsComposition.lean#L195-L199

import Definitions.hex_76.hex_29.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_ReplacementMaterialization
import Definitions.hex_77.hex_42.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_IncomingRowsExecution
import Definitions.hex_78.hex_5f.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_CountableExperimentCost
import Definitions.hex_37.hex_eb.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_PaidRowsComposition
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26PaidRowsComposition
open Classical MeasureTheory
open BDL26FiniteTannerSquare BDL26DecodingGraph BDL26ReplacementEmbedding
open BDL26RandomPerturbation BDL26FiniteEmbeddingExperiment
open BDL26ReplacementMaterialization BDL26IncomingRowsExecution
open BDL26RandomPhysicalLocality
open QEC.Coding.ProbabilisticConstruction.SphericalCap
open QEC.Coding.ProbabilisticConstruction.Resampling
open scoped ENNReal BigOperators

theorem QEC.Coding.BDL26PaidRowsComposition.totalCost_one {L : ℝ} (p : GeometricParameters L) (z : Experiment p 1) :
    totalCost p 1 z = (composedStageQuery p 0
      (incomingRows _ (BDL26RandomSeedEmbedding.seedPoint (perturbationOddScale p))) z.2).2 := by sorry
