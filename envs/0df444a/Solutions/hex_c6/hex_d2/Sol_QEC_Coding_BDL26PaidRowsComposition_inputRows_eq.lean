-- Prove2me | solution 1 for QEC.Coding.BDL26PaidRowsComposition.inputRows_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-11T07:51:20.55835+00:00
-- url     : https://prove2.me/submissions/d3fecb93-b0fc-4257-9f46-0fff59e99ffb

import Definitions.hex_76.hex_29.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_ReplacementMaterialization
import Definitions.hex_77.hex_42.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_IncomingRowsExecution
import Definitions.hex_78.hex_5f.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_CountableExperimentCost
import Definitions.hex_37.hex_eb.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_PaidRowsComposition
import Theorems.hex_7f.hex_19.Thm_QEC_Coding_BDL26PaidRowsComposition_run_rows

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
namespace QEC.Coding.BDL26PaidRowsComposition
theorem _root_.solution {L : ℝ} (p : GeometricParameters L) (N : ℕ) (i : Fin N) (z : Experiment p N) :
    inputRows p N i z = incomingRows (StagePresentation p i.val) (stageInput p N i z) :=
  run_rows p i.val _
end QEC.Coding.BDL26PaidRowsComposition
