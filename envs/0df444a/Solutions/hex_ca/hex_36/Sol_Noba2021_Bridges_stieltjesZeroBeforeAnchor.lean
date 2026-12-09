-- Prove2me | solution 1 for Noba2021.Bridges.stieltjesZeroBeforeAnchor
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:23:32.544919+00:00
-- url     : https://prove2.me/submissions/5e63fc1d-8b5a-4b90-8128-2d14d7cd4e41

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem solution (A : StieltjesFunction ℝ) (s : ℝ) (h : ∀ t < s, A t = 0) :
    A.measure (Iio s) = 0 := by
  have hbot : Tendsto A atBot (𝓝 0) := tendsto_const_nhds.congr'
    ((eventually_lt_atBot s).mono (fun t ht => (h t ht).symm))
  have hs : Tendsto A (𝓝[<] s) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (h t ht).symm
  have he := tendsto_nhds_unique (A.mono.tendsto_leftLim s) hs
  rw [A.measure_Iio hbot,he,sub_zero,ENNReal.ofReal_zero]
