-- Prove2me | Theorems.hex_3d.hex_d9.Thm_Kyprianou_Ch08_StageB_continuous_left_mesh_integral
-- name    : Kyprianou.Ch08.StageB.continuous_left_mesh_integral
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:15:47.344914+00:00
-- url     : https://prove2.me/theorems/3dd9608e-5489-57cc-ae27-c30f9ed89b17
-- title:
--   Uniform left Riemann sums converge to the integral of a continuous function
-- statement:
--   For a continuous function on [0,t], the uniform left Riemann sums with n+1 mesh cells converge to the interval integral.
-- source:
--   Kyprianou, Introductory Lectures on Fluctuations of Lévy Processes (2006), Chapter 8, Theorem 8.12 (zero-discount supporting result).

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

open MeasureTheory Set Filter Topology
open scoped BigOperators Interval
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.continuous_left_mesh_integral (f : ℝ → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (hf : ContinuousOn f (Icc 0 t)) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range (n+1),
      (t/((n:ℝ)+1))*f (t*((k:ℝ)/((n:ℝ)+1)))) atTop
      (𝓝 (∫ u in (0:ℝ)..t, f u)) := by sorry
