-- Prove2me | Theorems.hex_0d.hex_aa.Thm_Kyprianou_Ch10_LampertiRepair_continuous_time_sections_and_uniform_space_derivative
-- name    : Kyprianou.Ch10.LampertiRepair.continuous_time_sections_and_uniform_space_derivative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T14:03:53.638472+00:00
-- url     : https://prove2.me/theorems/0daa63d7-9d9e-556b-b974-38155ef4c8bf
-- title:
--   Continuous time sections and a uniform spatial derivative bound give continuity along a curve
-- statement:
--   Split the difference into fixed-parameter time variation and a mean-value spatial bound.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Set Filter
open scoped Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.continuous_time_sections_and_uniform_space_derivative (F D : ℝ → ℝ → ℝ) (p : ℝ → ℝ) (T : ℝ)
    (hp : ContinuousOn p (Icc 0 T)) (hPos : ∀ t ∈ Icc 0 T, 0 < p t)
    (hTime : ∀ q > 0, ContinuousOn (fun s => F s q) (Icc 0 T))
    (hDer : ∀ s ∈ Icc 0 T, ∀ q > 0, HasDerivAt (F s) (D s q) q)
    (hBound : ∀ d > (0 : ℝ), ∃ K ≥ 0, ∀ s ∈ Icc 0 T, ∀ q ≥ d, ‖D s q‖ ≤ K) :
    ContinuousOn (fun s => F s (p s)) (Icc 0 T) := by sorry
