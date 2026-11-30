-- Prove2me | solution 1 for ReturnMomentRegion.three_atom_realization
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T04:17:40.478598+00:00
-- url     : https://prove2.me/submissions/457a2e2b-cc34-47d0-8e5c-79ea0f401501

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators
theorem solution (a b x y : ℝ) (hab : a < b)
    (hax : a ≤ x) (hxb : x ≤ b) (hlo : x^2 ≤ y)
    (hhi : y ≤ (a+b)*x-a*b) :
    ∃ p q r : ℝ, 0 ≤ p ∧ 0 ≤ q ∧ 0 ≤ r ∧
      p+q+r=1 ∧ p*a+q*x+r*b=x ∧ p*a^2+q*x^2+r*b^2=y := by
  by_cases hx : x = a ∨ x = b
  · rcases hx with rfl | rfl
    · have : y = x^2 := by nlinarith
      subst y
      exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by ring, by ring, by ring⟩
    · have : y = x^2 := by nlinarith
      subst y
      exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by ring, by ring, by ring⟩
  · have hxa : a < x := lt_of_le_of_ne hax (Ne.symm (fun h => hx (Or.inl h)))
    have hxxb : x < b := lt_of_le_of_ne hxb (fun h => hx (Or.inr h))
    have hd : 0 < (x-a)*(b-x) := mul_pos (sub_pos.mpr hxa) (sub_pos.mpr hxxb)
    have he : 0 < b-a := sub_pos.mpr hab
    let t := (y-x^2)/((x-a)*(b-x))
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hlo) (le_of_lt hd)
    have ht1 : t ≤ 1 := by
      dsimp [t]
      apply (div_le_one hd).2
      nlinarith
    refine ⟨t*(b-x)/(b-a), 1-t, t*(x-a)/(b-a), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact div_nonneg (mul_nonneg ht0 (sub_nonneg.mpr hxb)) (le_of_lt he)
    · linarith
    · exact div_nonneg (mul_nonneg ht0 (sub_nonneg.mpr hax)) (le_of_lt he)
    · field_simp; ring
    · field_simp; ring
    · dsimp [t]
      field_simp [ne_of_gt hd, ne_of_gt he, ne_of_gt (sub_pos.mpr hxa), ne_of_gt (sub_pos.mpr hxxb)]
      <;> ring

