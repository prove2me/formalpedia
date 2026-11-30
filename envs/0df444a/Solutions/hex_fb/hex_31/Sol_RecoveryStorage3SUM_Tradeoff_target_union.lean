-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.target_union
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:26:48.681132+00:00
-- url     : https://prove2.me/submissions/cec8e56b-e9c1-4b0a-ac2f-0515a4c0ffa7

import Mathlib

set_option autoImplicit false

open MeasureTheory

theorem solution {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Tg : Finset ℤ) (Fail : ℤ → Set Ω) (n a d : ℝ) (hn : 0 < n)
    (hT : (Tg.card : ℝ) ≤ n ^ a) (hF : ∀ c ∈ Tg, μ.real (Fail c) ≤ n ^ (-(a + d))) :
    μ.real (⋃ c ∈ Tg, Fail c) ≤ n ^ (-d) := by
  have hp : 0 ≤ n ^ (-(a + d)) := (Real.rpow_pos_of_pos hn _).le
  calc μ.real (⋃ c ∈ Tg, Fail c) ≤ ∑ c ∈ Tg, μ.real (Fail c) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ c ∈ Tg, n ^ (-(a + d)) := Finset.sum_le_sum hF
    _ = Tg.card * n ^ (-(a + d)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ n ^ a * n ^ (-(a + d)) := mul_le_mul_of_nonneg_right hT hp
    _ = n ^ (-d) := by rw [← Real.rpow_add hn]; congr 1; ring
