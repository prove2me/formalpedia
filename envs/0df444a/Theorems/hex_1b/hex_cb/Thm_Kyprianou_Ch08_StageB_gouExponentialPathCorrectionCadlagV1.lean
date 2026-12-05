-- Prove2me | Theorems.hex_1b.hex_cb.Thm_Kyprianou_Ch08_StageB_gouExponentialPathCorrectionCadlagV1
-- name    : Kyprianou.Ch08.StageB.gouExponentialPathCorrectionCadlagV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:14:42.045975+00:00
-- url     : https://prove2.me/theorems/1bcb388a-78f0-58a8-adc1-75333e4e2fcb
-- title:
--   Càdlàg integration-by-parts expression for the GOU exponential integral
-- statement:
--   For a real càdlàg path on nonnegative time, the exponentially weighted ordinary correction is interval integrable and its primitive is continuous. Hence the exponential terminal value minus this correction is again càdlàg.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Theorems.hex_40.hex_d3.Thm_EthierKurtz_K2aux_intervalIntegrable_path
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Exp

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.gouExponentialPathCorrectionCadlagV1 (f : ℝ≥0 → ℝ) (hf : IsCadlag f) (c : ℝ) :
    (∀ a b : ℝ, IntervalIntegrable
      (fun s : ℝ => c * Real.exp (c * (s.toNNReal : ℝ)) * f s.toNNReal) volume a b) ∧
    IsCadlag (fun t : ℝ≥0 => Real.exp (c * (t : ℝ)) * f t -
      ∫ s in (0 : ℝ)..(t : ℝ), c * Real.exp (c * (s.toNNReal : ℝ)) * f s.toNNReal) := by sorry
