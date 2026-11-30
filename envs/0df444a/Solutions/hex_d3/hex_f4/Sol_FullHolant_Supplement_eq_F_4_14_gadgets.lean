-- Prove2me | solution 1 for FullHolant.Supplement.eq_F_4_14_gadgets
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:33:50.33781+00:00
-- url     : https://prove2.me/submissions/729210c9-1612-4f28-9399-a60a8f589333

import Mathlib

set_option autoImplicit false


theorem solution (p q : ℂ) (D E : Bool → Bool → Bool → Bool → ℂ)
    (hD : ∀ a b c d, D a b c d =
      if (a, b, c, d) = (false, true, false, true) then p
      else if (a, b, c, d) = (true, false, true, false) then q else 0)
    (hE : ∀ a b c d, E a b c d =
      if (a, b, c, d) = (false, false, true, true) ∨ (a, b, c, d) = (true, true, false, false)
      then 1 else 0) :
    (∀ x1 x2 y1 y2 : Bool, ∑ u : Bool, ∑ v : Bool, D x1 x2 u v * D y1 y2 (!u) (!v) =
      if (x1, y2, x2, y1) = (false, false, true, true) ∨ (x1, y2, x2, y1) = (true, true, false, false)
      then p * q else 0) ∧
    (∀ a1 a2 a3 b1 b2 b3 : Bool, ∑ u : Bool, E a1 a2 a3 u * E b1 b2 b3 (!u) =
      if (a1, a2, b3, a3, b1, b2) = (false, false, false, true, true, true) ∨
          (a1, a2, b3, a3, b1, b2) = (true, true, true, false, false, false) then 1 else 0) ∧
    (∀ a2 b1 b2 b3 : Bool,
      ∑ a1 : Bool, ∑ a3 : Bool, (if a1 = true then (1 : ℂ) else 0) * (if a3 = false then 1 else 0) *
        ∑ u : Bool, E a1 a2 a3 u * E b1 b2 b3 (!u) =
      if (b1, a2, b2, b3) = (false, true, false, true) then 1 else 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x1 x2 y1 y2
    simp only [hD, Fintype.sum_bool]
    cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> simp [mul_comm]
  · intro a1 a2 a3 b1 b2 b3
    simp only [hE, Fintype.sum_bool]
    cases a1 <;> cases a2 <;> cases a3 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp
  · intro a2 b1 b2 b3
    simp only [hE, Fintype.sum_bool]
    cases a2 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp

