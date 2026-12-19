-- Prove2me | solution 1 for PriorAgnosticAgg.RegGen_lehmer_mean_iff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T10:09:27.255646+00:00
-- url     : https://prove2.me/submissions/0919d15a-69d9-4129-ad2c-63c918fcbfa4

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Theorems.hex_f7.hex_17.Thm_PriorAgnosticAgg_RegGen_lehmer_mean
import Theorems.hex_42.hex_2f.Thm_PriorAgnosticAgg_RegGen_lehmer_mean_neg_half
import Theorems.hex_26.hex_d1.Thm_PriorAgnosticAgg_RegGen_lehmer_mean_lt_neg_half

universe u

namespace PriorAgnosticAgg

/-- **Exact characterization: the Lehmer mean `L_p` is general-minimax iff `-1/2 ≤ p ≤ 1`.** -/
theorem RegGen_lehmer_mean_iff_aux (p : ℝ) :
    let L : ℝ → ℝ → ℝ := fun x₁ x₂ =>
      if 0 < x₁ ∧ 0 < x₂ then (x₁ ^ p + x₂ ^ p) / (x₁ ^ (p - 1) + x₂ ^ (p - 1))
      else if 1 < p then max x₁ x₂ else if p = 1 then (x₁ + x₂) / 2 else 0
    RegGen.{u} L = ((1 / 4 : ℝ) : EReal) ↔ (-1/2 ≤ p ∧ p ≤ 1) := by
  intro L
  constructor
  · intro h
    by_contra hc
    rcases not_and_or.1 hc with h1 | h1
    · have h2 := RegGen_lehmer_mean_lt_neg_half.{u} p (not_le.1 h1)
      rw [h] at h2; exact lt_irrefl _ h2
    · have h2 := (RegGen_lehmer_mean.{u} p).2.1 (not_le.1 h1)
      rw [h] at h2; exact lt_irrefl _ h2
  · rintro ⟨h1, h2⟩
    exact RegGen_lehmer_mean_neg_half.{u} p h1 h2

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (p : ℝ) :
    let L : ℝ → ℝ → ℝ := fun x₁ x₂ =>
      if 0 < x₁ ∧ 0 < x₂ then (x₁ ^ p + x₂ ^ p) / (x₁ ^ (p - 1) + x₂ ^ (p - 1))
      else if 1 < p then max x₁ x₂ else if p = 1 then (x₁ + x₂) / 2 else 0
    RegGen.{u} L = ((1 / 4 : ℝ) : EReal) ↔ (-1/2 ≤ p ∧ p ≤ 1) :=
  RegGen_lehmer_mean_iff_aux.{u} p
