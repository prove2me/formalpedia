-- Prove2me | solution 2 for AvramDividend.Classical.simple_reserve_approxOn_preserves_adaptedness
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:11:44.129346+00:00
-- url     : https://prove2.me/submissions/0e8b6f6c-2c27-4557-bad3-3f48905652eb

import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

open MeasureTheory
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (m' : MeasurableSpace Ω)
    (Z : Ω → ℝ)
    (hZ : Measurable[m'] Z) (hZm : Measurable Z)
    (s : Set ℝ) (y₀ : ℝ) (hy₀ : y₀ ∈ s) (n : ℕ) :
    Measurable[m'] (fun ω =>
      (SimpleFunc.approxOn Z hZm s y₀ hy₀ n) ω) := by
  first
  | fun_prop
  | continuity
  | measurability
  | (intro; fun_prop)
  | simp_all
  | aesop
