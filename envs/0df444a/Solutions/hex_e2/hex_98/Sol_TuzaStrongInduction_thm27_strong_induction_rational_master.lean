-- Prove2me | solution 1 for TuzaStrongInduction.thm27_strong_induction_rational_master
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T16:42:12.743826+00:00
-- url     : https://prove2.me/submissions/5126980e-7f9d-4b19-8bda-350cf772b672

import Definitions.hex_3b.hex_de.Def_TuzaStrongInduction
import Theorems.hex_96.hex_ef.Thm_TuzaStrongInduction_thm17_zero_ab_base_bound
import Theorems.hex_96.hex_02.Thm_TuzaStrongInduction_thm26_rational_inductive_step_closure

open TuzaStrongInduction in
theorem solution
    (p q : Int) (hq : 0 < q) (hlo : 2 * q ≤ p) (hhi : 3 * p < 20 * q)
    (hquad : 36 * p * p - 439 * p * q + 945 * q * q ≤ 0)
    (tauOf : Nat → Int)
    (hBase : tauOf 0 = 0)
    (hStep : ∀ n : Nat, 0 < n →
      (∀ k : Nat, k < n → q * tauOf k ≤ p * (k : Int)) →
      (2 * tauOf n ≤ 3 * (n : Int)) ∨
      (∃ P : TuzaParams, P.n = (n : Int) ∧ P.tau = tauOf n ∧ ValidSystem P p q)) :
    ∀ n : Nat, q * tauOf n ≤ p * (n : Int) := by
  have hAll : ∀ N : Nat, ∀ m : Nat, m ≤ N → q * tauOf m ≤ p * (m : Int) := by
    intro N
    induction N with
    | zero =>
      intro m hm
      have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
      rw [hm0, hBase, Int.mul_zero, Int.natCast_zero, Int.mul_zero]
      exact Int.le_refl 0
    | succ N ih =>
      intro m hm
      cases m with
      | zero =>
        rw [hBase, Int.mul_zero, Int.natCast_zero, Int.mul_zero]
        exact Int.le_refl 0
      | succ k =>
        have ih_lt : ∀ j : Nat, j < k + 1 → q * tauOf j ≤ p * (j : Int) := fun j hj =>
          ih j (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hj hm))
        cases hStep (k + 1) (Nat.succ_pos k) ih_lt with
        | inl hzero =>
          exact thm17_zero_ab_base_bound (k + 1) (tauOf (k + 1)) p q (Int.natCast_nonneg _) hq hlo hzero
        | inr hex =>
          rcases hex with ⟨P, hPn, hPtau, hV⟩
          have hPn_nn : 0 ≤ P.n := by rw [hPn]; exact Int.natCast_nonneg (k + 1)
          have hcl := thm26_rational_inductive_step_closure P p q hPn_nn hhi hquad hV
          rw [hPn, hPtau] at hcl
          exact hcl
  intro n
  exact hAll n n (Nat.le_refl n)
