-- Prove2me | Theorems.hex_06.hex_a7.Thm_QEC_Coding_BDL26CountableEmbeddingExperiment_allFiniteSuccess_localMap
-- name    : QEC.Coding.BDL26CountableEmbeddingExperiment.allFiniteSuccess_localMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-11T03:04:05.878442+00:00
-- url     : https://prove2.me/theorems/06a7a9b7-e2bf-4967-a0eb-4c4061328ccb
-- title:
--   BDL26 Countable Embedding Experiment: all Finite Success local Map
-- statement:
--   The BDL26 Countable Embedding Experiment construction uses the all Finite Success local Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RandomPerturbation/CountableExperimentGeometry.lean#L57-L61
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RandomPerturbation/CountableExperimentGeometry.lean#L57-L61

import Definitions.hex_77.hex_ac.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_CountableExperiment
import Definitions.hex_99.hex_be.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_FiniteExperimentGeometry
import Definitions.hex_51.hex_9c.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_CountableExperimentGeometry
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26CountableEmbeddingExperiment
open Classical MeasureTheory ProbabilityTheory
open BDL26FiniteEmbeddingExperiment BDL26FiniteTannerSquare BDL26DecodingGraph
open BDL26ReplacementEmbedding BDL26RandomPerturbation BDL26RandomPhysicalLocality
open BDL26CSSHamiltonian Semantics Semantics.Davies
open QEC.Coding.ProbabilisticConstruction.SphericalCap
open QEC.Coding.ProbabilisticConstruction.Resampling

theorem QEC.Coding.BDL26CountableEmbeddingExperiment.allFiniteSuccess_localMap {L : ℝ} (p : GeometricParameters L)
    {omega : Omega p} (h : omega ∈ allFiniteSuccess p) (n : ℕ) :
    IsBoundedDensityLocalMap (StagePresentation p n) (levelMap p omega n) p.t := by sorry
