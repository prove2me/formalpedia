-- Prove2me | solution 1 for Kyprianou.Ch05.backwardWindowCofinalSequenceV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T17:44:15.867131+00:00
-- url     : https://prove2.me/submissions/2c9e4b82-9e74-440d-9be5-207a47541a0a

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology
/-- A simple increasing sequence of positive spatial lower endpoints is cofinal below any fixed positive level. -/
theorem solution
    (x : ℝ) (hx : 0 < x) :
    ∃ r : ℕ → ℝ, Monotone r ∧ (∀ n, 0 < r n ∧ r n < x) ∧
      (∀ y : ℝ, y < x → ∃ n, y < r n) := by
  let r : ℕ → ℝ := fun n => x - x / ((n : ℝ)+2)
  refine ⟨r,?_,?_,?_⟩
  · intro n m hnm
    dsimp [r]
    have hn : (0 : ℝ) < (n : ℝ)+2 := by positivity
    have hnm' : (n : ℝ)+2 ≤ (m : ℝ)+2 := by exact_mod_cast Nat.add_le_add_right hnm 2
    exact sub_le_sub_left (div_le_div_of_nonneg_left hx.le hn hnm') x
  · intro n
    have hn : (1 : ℝ) < (n : ℝ)+2 := by
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdiv : x / ((n : ℝ)+2) < x := by
      apply (div_lt_iff₀ (by linarith : (0 : ℝ) < (n : ℝ)+2)).2
      nlinarith
    exact ⟨sub_pos.mpr hdiv,sub_lt_self _ (div_pos hx (by positivity))⟩
  · intro y hy
    obtain ⟨n,hn⟩ := exists_nat_gt (x/(x-y))
    refine ⟨n,?_⟩
    have hden : (0 : ℝ) < (n : ℝ)+2 := by positivity
    have hmul := (div_lt_iff₀ (sub_pos.mpr hy)).mp hn
    have hdiv : x/((n : ℝ)+2) < x-y := by
      apply (div_lt_iff₀ hden).2
      nlinarith
    dsimp [r]
    linarith
