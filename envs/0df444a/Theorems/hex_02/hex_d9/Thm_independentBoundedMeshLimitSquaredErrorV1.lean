-- Prove2me | Theorems.hex_02.hex_d9.Thm_independentBoundedMeshLimitSquaredErrorV1
-- name    : independentBoundedMeshLimitSquaredErrorV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T14:22:31.712474+00:00
-- url     : https://prove2.me/theorems/02d95f4a-8511-5208-b32b-2190954f1b92
-- title:
--   Squared error bound for limits of bounded independent mesh rewards
-- statement:
--   For pairwise independent rewards in [0,1] on each mesh, if their sums converge almost surely and the summed means converge to m from below, then the limiting sum has squared error about m at most m.
-- source:
--   Kyprianou (2006), Chapter 7, Theorem 7.7

import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal BigOperators
set_option autoImplicit false

theorem independentBoundedMeshLimitSquaredErrorV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k : ℕ → ℕ) (W : ∀ n : ℕ, Fin (k n) → Ω → ℝ)
    (hW : ∀ n i, Measurable (W n i))
    (hB : ∀ n i, ∀ᵐ w ∂P, 0 ≤ W n i w ∧ W n i w ≤ 1)
    (hI : ∀ n, Pairwise (fun i j : Fin (k n) => IndepFun (W n i) (W n j) P))
    (A : Ω → ℝ) (m : ℝ)
    (hA : ∀ᵐ w ∂P, Tendsto (fun n => ∑ i, W n i w) atTop (𝓝 (A w)))
    (hM : Tendsto (fun n => ∑ i, ∫ w, W n i w ∂P) atTop (𝓝 m))
    (hbound : ∀ n, (∑ i, ∫ w, W n i w ∂P) ≤ m) :
    (∫⁻ w, ENNReal.ofReal ((A w - m)^2) ∂P) ≤ ENNReal.ofReal m := by sorry
