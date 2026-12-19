-- Prove2me | solution 1 for PriorAgnosticAgg.RegGen_power_mean_pos_iff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T08:48:33.987715+00:00
-- url     : https://prove2.me/submissions/a382dc8f-30fe-4067-848f-876727ad7c40

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Theorems.hex_1d.hex_db.Thm_PriorAgnosticAgg_RegGen_power_mean_small_eq
import Theorems.hex_a0.hex_f9.Thm_PriorAgnosticAgg_RegGen_power_mean_le4_eq
import Theorems.hex_4e.hex_f5.Thm_PriorAgnosticAgg_RegGen_power_mean_gt_four

universe u

open PriorAgnosticAgg in
theorem solution (p : ℝ) (hp : 0 < p) :
    RegGen.{u} (fun x₁ x₂ => ((x₁ ^ p + x₂ ^ p) / 2) ^ (1 / p)) = ((1 / 4 : ℝ) : EReal) ↔ p ≤ 4 := by
  constructor
  · intro h
    by_contra h4
    have := RegGen_power_mean_gt_four.{u} p (lt_of_not_ge h4)
    rw [h] at this
    exact lt_irrefl _ this
  · intro h4
    rcases le_total p 1 with h1 | h1
    · exact RegGen_power_mean_small_eq.{u} p ⟨hp, h1⟩
    · exact RegGen_power_mean_le4_eq.{u} p ⟨h1, h4⟩
