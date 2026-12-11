-- Prove2me | solution 1 for Airr_8DCR4W.DerandSunflowerSharp.eKraw_all_false
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:05:01.819058+00:00
-- url     : https://prove2.me/submissions/b8d087ef-e0d6-44e3-9259-fe7b33f62336

import Definitions.hex_cb.hex_6c.Def_DerandSunflowerSharp_8DCR4W
import Theorems.hex_04.hex_b1.Thm_Airr_8DCR4W_DerandSunflowerSharp_binom_zero_right

open Airr_8DCR4W.DerandSunflowerSharp Airr_8DCR4W.DerandSunflowerSharp.RatQ Airr_8DCR4W DerandSunflowerSharp RatQ

theorem solution (a b : Int) :
    ∀ (m j : Nat), eKraw a b j (List.replicate m false) = (binom m j : Int) * a ^ j := by
  intro m
  induction m with
  | zero =>
    intro j
    cases j with
    | zero => simp only [List.replicate, eKraw, binom, Int.natCast_one, Int.pow_zero, Int.mul_one]
    | succ k => simp only [List.replicate, eKraw, binom, Int.natCast_zero, Int.zero_mul]
  | succ m ih =>
    intro j
    cases j with
    | zero =>
      simp only [List.replicate, eKraw, binom_zero_right, Int.natCast_one, Int.pow_zero, Int.mul_one]
    | succ k =>
      simp only [List.replicate, eKraw, Bool.false_eq_true, ↓reduceIte]
      rw [ih (k + 1), ih k]
      have hpas : (binom (m + 1) (k + 1) : Int) = (binom m k : Int) + (binom m (k + 1) : Int) := by
        change ((binom m k + binom m (k + 1) : Nat) : Int) = _
        exact Int.natCast_add _ _
      rw [hpas, Int.add_mul]
      have hpow : a * ((binom m k : Int) * a ^ k) = (binom m k : Int) * a ^ (k + 1) := by
        rw [Int.mul_left_comm, ← Int.pow_succ']
      rw [hpow, Int.add_comm]
