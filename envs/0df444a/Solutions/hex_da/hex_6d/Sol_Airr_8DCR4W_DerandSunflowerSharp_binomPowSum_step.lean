-- Prove2me | solution 1 for Airr_8DCR4W.DerandSunflowerSharp.binomPowSum_step
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T08:07:48.996467+00:00
-- url     : https://prove2.me/submissions/c443eb41-4d78-43d4-b7d3-bfd9e62c97d2

import Definitions.hex_cb.hex_6c.Def_DerandSunflowerSharp_8DCR4W

open Airr_8DCR4W.DerandSunflowerSharp Airr_8DCR4W.DerandSunflowerSharp.RatQ Airr_8DCR4W DerandSunflowerSharp RatQ

theorem solution (n x y : Nat) :
    ∀ k : Nat, k ≤ n →
      binomPowSum (n + 1) x y (k + 1) =
      y * binomPowSum n x y (k + 1) + x * binomPowSum n x y k := by
  have h0 : ∀ n j : Nat, n < j → binom n j = 0 := by
    intro n
    induction n with
    | zero => intro j hj; cases j with
      | zero => omega
      | succ j => simp [binom]
    | succ n ih => intro j hj; cases j with
      | zero => omega
      | succ j => simp [binom, ih j (by omega), ih (j+1) (by omega)]
  have L : ∀ j : Nat, y * (binom n (j+1) * x^(j+1) * y^(n-(j+1))) = binom n (j+1) * x^(j+1) * y^(n-j) := by
    intro j
    by_cases h : j + 1 ≤ n
    · have : n - j = (n - (j+1)) + 1 := by omega
      have e : y^(n-(j+1)+1) = y^(n-(j+1))*y := Nat.pow_succ _ _
      rw [this, e]
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    · simp [h0 n (j+1) (by omega)]
  have R : ∀ j : Nat, x * (binom n j * x^j * y^(n-j)) = binom n j * x^(j+1) * y^(n-j) := by
    intro j
    have e : x^(j+1) = x^j*x := Nat.pow_succ _ _
    rw [e]
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  intro k
  induction k with
  | zero =>
    intro _
    have a1 := L 0
    have a2 := R 0
    have a3 : binom (n+1) 1 = binom n 0 + binom n 1 := rfl
    have a4 : binom (n+1) 0 = 1 := rfl
    have a5 : binom n 0 = 1 := by cases n <;> rfl
    show binomPowSum (n+1) x y 0 + binom (n+1) (0+1) * x^(0+1) * y^(n+1-(0+1)) = _
    show _ = y * (binomPowSum n x y 0 + binom n (0+1) * x^(0+1) * y^(n-(0+1))) + x * binomPowSum n x y 0
    have a1' : y * (binom n 1 * x * y^(n-1)) = binom n 1 * x * y^n := by simpa using a1
    simp only [binomPowSum, a3, a4, a5, Nat.zero_add, Nat.pow_zero, Nat.one_mul, Nat.pow_one, Nat.add_sub_cancel, Nat.mul_one, Nat.pow_succ, Nat.mul_add, Nat.add_mul, Nat.sub_zero]
    simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] at a1' ⊢
    rw [a1'] at *
    done
  | succ k ih =>
    intro hk
    have ih' := ih (by omega)
    have l1 := L (k+1)
    have r1 := R (k+1)
    have e : n + 1 - (k + 1 + 1) = n - (k+1) := by omega
    have hb : binom (n+1) (k+1+1) = binom n (k+1) + binom n (k+1+1) := rfl
    have step1 : binomPowSum (n+1) x y (k+1+1) = binomPowSum (n+1) x y (k+1) + binom (n+1) (k+1+1) * x^(k+1+1) * y^(n+1-(k+1+1)) := rfl
    have step2 : ∀ m, binomPowSum n x y (m+1) = binomPowSum n x y m + binom n (m+1) * x^(m+1) * y^(n-(m+1)) := fun m => rfl
    rw [step1, ih', hb, e, step2 (k+1), step2 k]
    simp only [Nat.mul_add, Nat.add_mul] at l1 r1 ⊢
    rw [l1, r1]
    omega
