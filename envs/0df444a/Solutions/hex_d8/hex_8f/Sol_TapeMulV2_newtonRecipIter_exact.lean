-- Prove2me | solution 1 for TapeMulV2.newtonRecipIter_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:05:59.636149+00:00
-- url     : https://prove2.me/submissions/9baebcf0-07d3-4a16-83cd-1a833e97b0c1

import Definitions.hex_3f.hex_f6.Def_TapeMultiplicationV2_927T02

open TapeMulV2 TapeMulV2.DyadicVec TapeMulV2.DyadicMat DyadicVec DyadicMat

theorem solution (d S x0 : Int) (k : Nat) :
    (newtonRecipIter d k S x0).1 = S ^ (2 ^ k) ∧
    (newtonRecipIter d k S x0).1 - d * (newtonRecipIter d k S x0).2 = (S - d * x0) ^ (2 ^ k) := by
  induction k with
  | zero => simp [newtonRecipIter, Int.pow_one]
  | succ k ih =>
      simp only [newtonRecipIter]
      rcases ih with ⟨hS, hR⟩
      generalize newtonRecipIter d k S x0 = p at *
      rcases p with ⟨Sk, xk⟩
      simp only at *
      have hpowS : Sk * Sk = S ^ (2 ^ (k + 1)) := by
        rw [hS, Nat.pow_succ, Nat.mul_two, Int.pow_add]
      have hstep : Sk * Sk - d * (xk * (2 * Sk - d * xk)) = (Sk - d * xk) * (Sk - d * xk) := by
        have h1 : d * (xk * (2 * Sk - d * xk)) = (d * xk) * (2 * Sk - d * xk) := by
          rw [← Int.mul_assoc]
        rw [h1, Int.mul_sub, Int.sub_mul, Int.mul_sub, Int.mul_sub]
        have hc : (d * xk) * (2 * Sk) = Sk * (d * xk) + (d * xk) * Sk := by
          have ha : (d * xk) * (2 * Sk) = 2 * ((d * xk) * Sk) := by
            rw [← Int.mul_assoc, Int.mul_comm (d * xk) 2, Int.mul_assoc]
          have hb : Sk * (d * xk) = (d * xk) * Sk := Int.mul_comm Sk (d * xk)
          omega
        rw [hc]; omega
      have hpowR : (Sk - d * xk) * (Sk - d * xk) = (S - d * x0) ^ (2 ^ (k + 1)) := by
        rw [hR, Nat.pow_succ, Nat.mul_two, Int.pow_add]
      exact ⟨hpowS, by rw [hstep, hpowR]⟩
