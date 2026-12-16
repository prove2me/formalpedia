-- Prove2me | solution 1 for Sublemma.MO.mo_513707
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T19:46:43.38149+00:00
-- url     : https://prove2.me/submissions/fa3a7c0c-480d-438e-a9c3-5ccf426db295

import Mathlib.Tactic.Abel

set_option autoImplicit false

theorem solution : ∀ {G : Type*} [AddCommGroup G] (a b c d : G)
    (_h₁ : -a+b = 0)
    (_h₂ : -(3:ℤ) • b+c+d = 0)
    (_h₆ : (2:ℤ) • a-(3:ℤ) • b+(2:ℤ) • c = 0)
    (_h₇ : a-(2:ℤ) • b+c = 0),
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  intro G _ a b c d h1 h2 h6 h7
  have hab : a=b := by
    apply sub_eq_zero.mp
    calc
      a-b = -(-a+b) := by abel
      _ = 0 := by rw [h1,neg_zero]
  subst b
  have hca : c=a := by
    apply sub_eq_zero.mp
    calc
      c-a = a-(2 : ℤ) • a+c := by abel
      _ = 0 := h7
  subst c
  have ha : a=0 := by
    calc
      a = (2 : ℤ) • a-(3 : ℤ) • a+(2 : ℤ) • a := by abel
      _ = 0 := h6
  have hd : d=0 := by simpa only [ha,zsmul_zero,add_zero,zero_add] using h2
  exact ⟨ha,ha,ha,hd⟩
