-- Prove2me | solution 1 for Mata2024.Bridges.recursiveSegmentRegulatorBalance
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:26:08.848174+00:00
-- url     : https://prove2.me/submissions/0de8d290-9a46-4b8e-8851-70d54f83ab23

import Mathlib
open Function
set_option autoImplicit false

theorem solution (x : ℝ) (driverStep mark : ℕ → ℝ)
    (prevL prevR : ℕ → ℝ → ℝ) :
    let start : ℕ → ℝ := Nat.rec x (fun n z => z+driverStep n+mark n-prevL n z+prevR n z)
    ∀ n : ℕ, start n = x+(∑ j ∈ Finset.range n,(driverStep j+mark j)) -
      (∑ j ∈ Finset.range n,prevL j (start j))+(∑ j ∈ Finset.range n,prevR j (start j)) := by
  intro start n
  induction n with
  | zero => simp [start]
  | succ k ih =>
    have h : start (k+1) = start k + driverStep k + mark k - prevL k (start k) + prevR k (start k) := rfl
    rw [h, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    ring
