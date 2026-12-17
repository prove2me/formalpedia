-- Prove2me | solution 1 for Sublemma.MO.mo_369735
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-17T02:17:48.599239+00:00
-- url     : https://prove2.me/submissions/80a84eaf-d578-41b2-865b-88e5cc3030d4

import Mathlib
import Definitions.hex_be.hex_83.Def_Sublemma_Rem_mo_369735

set_option autoImplicit false
set_option maxHeartbeats 1000000

open Problem

namespace MO369735

/-- The sum of the first `k` odd numbers is `k ^ 2`. -/
theorem oddSum_eq (k : ℕ) : oddSum k = k ^ 2 := by
  induction k with
  | zero => simp [oddSum]
  | succ n ih =>
      simp only [oddSum, Finset.sum_range_succ] at *
      rw [ih]; ring

/-- The odd-subtraction algorithm computes the integer square root. -/
theorem alg_eq (n : ℕ) : alg n = Nat.sqrt n := by
  have hpred : ∀ k : ℕ, (oddSum k ≤ n) ↔ k ^ 2 ≤ n := by
    intro k; rw [oddSum_eq]
  rw [alg, Nat.findGreatest_eq_iff]
  refine ⟨Nat.sqrt_le_self n, ?_, ?_⟩
  · intro _
    exact (hpred _).mpr (Nat.sqrt_le' n)
  · intro k hk _ hcon
    have : n < k ^ 2 := Nat.sqrt_lt'.mp hk
    exact absurd ((hpred k).mp hcon) (not_le.mpr this)

/-- `Nat.sqrt` is the floor of the real square root. -/
theorem floor_sqrt (m : ℕ) : Nat.floor (Real.sqrt (m : ℝ)) = Nat.sqrt m := by
  have hnn : (0:ℝ) ≤ (m : ℝ) := by positivity
  refine Nat.floor_eq_iff (Real.sqrt_nonneg _) |>.mpr ⟨?_, ?_⟩
  · have h1 : ((Nat.sqrt m : ℝ)) ^ 2 ≤ (m : ℝ) := by
      exact_mod_cast Nat.sqrt_le' m
    calc ((Nat.sqrt m : ℕ) : ℝ) = Real.sqrt (((Nat.sqrt m : ℝ)) ^ 2) := by
            rw [Real.sqrt_sq (by positivity)]
      _ ≤ Real.sqrt (m : ℝ) := Real.sqrt_le_sqrt h1
  · have h2 : (m : ℝ) < ((Nat.sqrt m : ℝ) + 1) ^ 2 := by
      have hc : (m : ℝ) < (((Nat.sqrt m).succ : ℕ) : ℝ) ^ 2 := by
        exact_mod_cast Nat.lt_succ_sqrt' m
      push_cast at hc
      exact hc
    calc Real.sqrt (m : ℝ) < Real.sqrt (((Nat.sqrt m : ℝ) + 1) ^ 2) :=
          Real.sqrt_lt_sqrt hnn h2
      _ = (Nat.sqrt m : ℝ) + 1 := by rw [Real.sqrt_sq (by positivity)]

theorem scale (n d : ℕ) :
    Nat.sqrt (n * 100 ^ d) = Nat.floor (Real.sqrt (n : ℝ) * (10 : ℝ) ^ d) := by
  rw [← floor_sqrt]
  congr 1
  have h100 : ((10:ℝ) ^ d) ^ 2 = (100:ℝ) ^ d := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hcast : ((n * 100 ^ d : ℕ) : ℝ) = (n : ℝ) * ((10:ℝ) ^ d) ^ 2 := by
    rw [h100]; push_cast; ring
  rw [hcast, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

end MO369735

theorem solution :
    (∀ n : ℕ, alg n = Nat.sqrt n) ∧
    (∀ (n d : ℕ),
      Nat.sqrt (n * 100 ^ d) = Nat.floor (Real.sqrt (n : ℝ) * (10 : ℝ) ^ d)) :=
  ⟨MO369735.alg_eq, MO369735.scale⟩
