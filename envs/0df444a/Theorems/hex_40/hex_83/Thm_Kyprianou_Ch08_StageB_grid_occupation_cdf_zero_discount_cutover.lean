-- Prove2me | Theorems.hex_40.hex_83.Thm_Kyprianou_Ch08_StageB_grid_occupation_cdf_zero_discount_cutover
-- name    : Kyprianou.Ch08.StageB.grid_occupation_cdf_zero_discount_cutover
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:59:06.267586+00:00
-- url     : https://prove2.me/theorems/4083ac4c-75cb-515b-93af-cdbd209f4cb2
-- title:
--   Fixed-grid occupation CDF extends to zero discount at a nonsingular secant
-- statement:
--   If the positive-discount occupation CDF equals a scale-function secant formula and the scale and primitive are continuous in the discount, the same formula holds at zero as long as its grid denominator at zero is nonzero.
-- source:
--   Kyprianou, Introductory Lectures on Fluctuations of Lévy Processes (2006), Chapter 8, Theorem 8.12 (zero-discount supporting result).

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.grid_occupation_cdf_zero_discount_cutover (μ : Measure ℝ≥0) (g : ℝ≥0 → ℝ≥0∞) (hg : AEMeasurable g μ)
    (W J : ℝ → ℝ → ℝ) (x a y d : ℝ) (hx : x ≤ a) (ha : 0 ≤ a)
    (hy : 0 ≤ y) (hd : 0 < d) (hStep : W 0 a < W 0 (a+d))
    (hw : ∀ z : ℝ, 0 ≤ z → Tendsto (fun q => W q z) (𝓝[>] 0) (𝓝 (W 0 z)))
    (hj : ∀ z : ℝ, 0 ≤ z → Tendsto (fun q => J q z) (𝓝[>] 0) (𝓝 (J 0 z)))
    (hPositive : ∀ q : ℝ, 0 < q → W q a < W q (a+d) →
      (∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (-q*(t:ℝ))) * g t ∂μ) =
        ENNReal.ofReal (W q (a-x) * ((J q (y+d) - J q y) / (W q (a+d) - W q a)) -
          J q (max (y-x) 0))) :
    (∫⁻ t, g t ∂μ) =
      ENNReal.ofReal (W 0 (a-x) * ((J 0 (y+d) - J 0 y) / (W 0 (a+d) - W 0 a)) -
        J 0 (max (y-x) 0)) := by sorry
