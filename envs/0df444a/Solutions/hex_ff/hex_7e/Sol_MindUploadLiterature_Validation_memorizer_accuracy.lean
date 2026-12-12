-- Prove2me | solution 1 for MindUploadLiterature.Validation.memorizer_accuracy
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T19:18:06.339505+00:00
-- url     : https://prove2.me/submissions/0129419f-abe9-45dc-b541-682155acc08b

import Definitions.hex_26.hex_2c.Def_MLF_Validation
import Mathlib.Data.Fintype.BigOperators

open MindUploadLiterature.Validation

private theorem unseen (n : ℕ) (T : Finset (Fin n)) (u : Fin n)
    (hu : u ∉ T) (p : (Fin n → Bool) → Bool) (hp : DependsOn T p) :
    Accuracy p u = (1 / 2 : ℝ) := by
  let flip (y : Fin n → Bool) (v : Fin n) := if v = u then !(y v) else y v
  have inv : Function.Involutive flip := by
    intro y
    funext v
    by_cases hv : v = u <;> simp [flip, hv]
  let e : Equiv.Perm (Fin n → Bool) := ⟨flip, flip, inv, inv⟩
  let score (y : Fin n → Bool) : ℝ := if p y = y u then 1 else 0
  have pair (y : Fin n → Bool) : score y + score (e y) = 1 := by
    have heq : p (flip y) = p y := by
      apply hp
      intro v hv
      have hne : v ≠ u := fun h => hu (h ▸ hv)
      simp [flip, hne]
    change score y + score (flip y) = 1
    unfold score
    rw [heq]
    simp only [flip, if_pos rfl]
    cases p y <;> cases y u <;> simp
  have hsum : (∑ y, score y) + ∑ y, score y = (2 : ℝ) ^ n := by
    calc
      _ = (∑ y, score y) + ∑ y, score (e y) := by rw [Equiv.sum_comp e score]
      _ = ∑ y, (score y + score (e y)) := (Finset.sum_add_distrib).symm
      _ = (2 : ℝ) ^ n := by simp [pair, Fintype.card_fun]
  change (∑ y, score y) / (2 : ℝ) ^ n = 1 / 2
  rw [div_eq_div_iff (pow_pos zero_lt_two n).ne' zero_lt_two.ne', mul_two, one_mul]
  exact hsum

theorem solution (n : ℕ) (T : Finset (Fin n)) (u : Fin n) :
    Accuracy (Memorize T u) u = if u ∈ T then (1 : ℝ) else (1 / 2 : ℝ) := by
  by_cases hu : u ∈ T
  · rw [if_pos hu]
    unfold Accuracy
    simp [Memorize, hu, Fintype.card_fun, (pow_pos (zero_lt_two : (0:ℝ) < 2) n).ne']
  · rw [if_neg hu]
    apply unseen n T u hu
    intro y z _
    simp [Memorize, hu]
