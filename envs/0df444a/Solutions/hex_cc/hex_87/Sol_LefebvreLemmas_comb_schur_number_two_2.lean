-- Prove2me | solution 2 for LefebvreLemmas.comb_schur_number_two
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:38:07.306064+00:00
-- url     : https://prove2.me/submissions/15e57c95-7d54-4c58-8af2-1df7cf7eb434

import Mathlib

set_option autoImplicit false

theorem solution :
    (∀ c : ℕ → Bool, ∃ x y, 1 ≤ x ∧ x ≤ y ∧ x + y ≤ 5 ∧ c x = c y ∧ c x = c (x + y)) ∧
    (∃ c : ℕ → Bool, ∀ x y, 1 ≤ x → x ≤ y → x + y ≤ 4 → ¬ (c x = c y ∧ c x = c (x + y))) := by
  constructor
  · intro c
    by_contra h
    push Not at h
    have h11 : c 1 = c 1 → c 1 ≠ c 2 := h 1 1 (by norm_num) (by norm_num) (by norm_num)
    have h22 : c 2 = c 2 → c 2 ≠ c 4 := h 2 2 (by norm_num) (by norm_num) (by norm_num)
    have h13 : c 1 = c 3 → c 1 ≠ c 4 := h 1 3 (by norm_num) (by norm_num) (by norm_num)
    have h14 : c 1 = c 4 → c 1 ≠ c 5 := h 1 4 (by norm_num) (by norm_num) (by norm_num)
    have h23 : c 2 = c 3 → c 2 ≠ c 5 := h 2 3 (by norm_num) (by norm_num) (by norm_num)
    revert h11 h22 h13 h14 h23
    generalize c 1 = a1
    generalize c 2 = a2
    generalize c 3 = a3
    generalize c 4 = a4
    generalize c 5 = a5
    revert a1 a2 a3 a4 a5
    decide
  · refine ⟨fun m => decide (m = 1 ∨ m = 4), fun x y hx hxy hs => ?_⟩
    have hx4 : x ≤ 4 := by omega
    have hy4 : y ≤ 4 := by omega
    interval_cases x <;> interval_cases y <;> simp_all
