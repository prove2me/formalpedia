-- Prove2me | solution 2 for QEC.Coding.BDL26CountableEmbeddingExperiment.measurable_restrictTables
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:33:11.496581+00:00
-- url     : https://prove2.me/submissions/c041e949-559c-49f7-8d15-425a48ab3a02

import Definitions.hex_3b.hex_2a.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_FiniteExperiment
import Definitions.hex_8b.hex_e5.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_CountableExperiment_Core
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26CountableEmbeddingExperiment
open Classical MeasureTheory ProbabilityTheory
open BDL26FiniteEmbeddingExperiment BDL26RandomPerturbation
open QEC.Coding.ProbabilisticConstruction.SphericalCap
open QEC.Coding.ProbabilisticConstruction.Resampling
theorem solution {L : ℝ} (p : GeometricParameters L) (n : ℕ) :
    Measurable (restrictTables p n) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold restrictTables; first | fun_prop | continuity | measurability | simp_all | aesop)
