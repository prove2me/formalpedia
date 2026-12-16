-- Prove2me | solution 1 for Sublemma.MSE.mse_3626667
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T20:53:23.10243+00:00
-- url     : https://prove2.me/submissions/68c5fec0-4743-424e-9db7-06762d129e3b

import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

theorem solution : ∀ (q k n i : ℕ) (hq : q.Prime) (hqn : q < n) (hprod : i*ArithmeticFunction.sigma 1 (q^k)=2*n^2) (hdiv : i ∣ ArithmeticFunction.sigma 1 (q^k)), k ≠ 1 := by
  intro q k n i hq hqn hprod hdiv
  rintro rfl
  have hs : ArithmeticFunction.sigma 1 (q ^ 1) = q + 1 := by
    rw [ArithmeticFunction.sigma_apply_prime_pow hq]
    simp [Finset.sum_range_succ]
    ring
  rw [hs] at hprod hdiv
  have hi : i ≤ q + 1 := Nat.le_of_dvd (by omega) hdiv
  have h1 : 2 * n ^ 2 ≤ (q + 1) ^ 2 := by
    rw [← hprod, sq]
    exact Nat.mul_le_mul_right _ hi
  have h2 : (q + 1) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hn : 0 < n := by omega
  have : 0 < n ^ 2 := by positivity
  omega
