-- Prove2me | Theorems.hex_19.hex_8a.Thm_Kyprianou_Ch10_Exercise102Repair_upper_killed_interval_density_limit
-- name    : Kyprianou.Ch10.Exercise102Repair.upper_killed_interval_density_limit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T17:58:35.347477+00:00
-- url     : https://prove2.me/theorems/198ae6ae-feb4-5ec5-8101-4ab0886012af
-- title:
--   Two-sided scale density converges to the upper-killed density
-- statement:
--   The tail ratio tends to one, giving convergence on every bounded spatial test under an integrable scale bound.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal Topology
open Kyprianou.Ch08.StageB

theorem Kyprianou.Ch10.Exercise102Repair.upper_killed_interval_density_limit
    (W : ℝ → ℝ) (hW : Measurable W) (hWnon : ∀ y, 0 ≤ W y)
    (hWmono : MonotoneOn W (Ici 0))
    (x R : ℝ) (hx : 0 ≤ x) (hR : 0 ≤ R) (a : ℕ → ℝ)
    (ha : ∀ n, x ≤ a n) (hWa : ∀ n, 0 < W (a n))
    (hRatio : Tendsto (fun n : ℕ => W (a n - x) / W (a n)) atTop (𝓝 1))
    (B : Set ℝ) (hB : MeasurableSet B) :
    Tendsto
      (fun n => ∫⁻ y in B ∩ Icc (0 : ℝ) R,
        ENNReal.ofReal (killedIntervalDensity W (a n) (a n-x) (a n-y)))
      atTop
      (𝓝 (∫⁻ y in B ∩ Icc (0 : ℝ) R, ENNReal.ofReal (W y - W (y-x)))) := by sorry
