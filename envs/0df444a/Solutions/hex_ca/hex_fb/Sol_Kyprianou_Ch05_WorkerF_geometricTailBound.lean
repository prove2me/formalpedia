-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.geometricTailBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:06:05.202519+00:00
-- url     : https://prove2.me/submissions/e5695e38-cce8-4523-94d9-ff0cd41ad8f2

import Mathlib
open MeasureTheory Filter Set
open scoped Topology
set_option autoImplicit false


/-- Induct on integer translations using the one-step bound. -/
theorem solution (H : ℝ → ℝ) (N q : ℝ)
    (hq : 0 ≤ q) (hstep : ∀ x, N ≤ x → H (x+1) ≤ q * H x) :
    ∀ n : ℕ, H (N+(n : ℝ)) ≤ H N * q^n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hn0 : 0 ≤ (n : ℝ) := by positivity
    have hn : N ≤ N+(n : ℝ) := by linarith
    calc
      H (N+((n+1 : ℕ) : ℝ)) = H (N+(n : ℝ)+1) := by
        congr 1 <;> push_cast <;> ring
      _ ≤ q * H (N+(n : ℝ)) := hstep _ hn
      _ ≤ q * (H N * q^n) := mul_le_mul_of_nonneg_left ih hq
      _ = H N * q^(n+1) := by rw [pow_succ]; ring

