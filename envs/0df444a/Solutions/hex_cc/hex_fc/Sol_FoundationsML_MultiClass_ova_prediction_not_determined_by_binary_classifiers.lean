-- Prove2me | solution 1 for FoundationsML.MultiClass.ova_prediction_not_determined_by_binary_classifiers
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T07:59:48.312525+00:00
-- url     : https://prove2.me/submissions/887c64a7-0622-4389-81c2-3f38a3d39185

import Mathlib

theorem solution :
    ∃ (f g : Fin 2 → Fin 2 → ℝ),
      (∀ l x, Real.sign (f l x) = Real.sign (g l x)) ∧
      (∀ l, (∀ x, |f l x| ≤ 1) ∧ (∃ x, |f l x| = 1)) ∧
      (∀ l, (∀ x, |g l x| ≤ 1) ∧ (∃ x, |g l x| = 1)) ∧
      ∃ x, (∀ l, l ≠ 0 → f l x < f 0 x) ∧ (∀ l, l ≠ 1 → g l x < g 1 x) := by
  refine ⟨fun l x => if l = x then 1 else 1 / 2, fun l x => if l = x then 1 / 2 else 1,
    ?_, ?_, ?_, 0, ?_, ?_⟩
  · intro l x
    dsimp only; split_ifs <;> norm_num [Real.sign_of_pos]
  · intro l
    refine ⟨fun x => ?_, l, by simp⟩
    dsimp only; split_ifs <;> norm_num [abs_of_pos]
  · intro l
    refine ⟨fun x => ?_, ?_⟩
    · dsimp only; split_ifs <;> norm_num [abs_of_pos]
    · refine ⟨if l = 0 then 1 else 0, ?_⟩
      fin_cases l <;> simp
  · intro l hl
    fin_cases l
    · exact absurd rfl hl
    · simp
      norm_num
  · intro l hl
    fin_cases l
    · simp; norm_num
    · exact absurd rfl hl
