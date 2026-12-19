-- Prove2me | solution 1 for PrimeGap186.trial_integer_difference_stream
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T14:43:32.201634+00:00
-- url     : https://prove2.me/submissions/b4636cf5-d613-4c5d-a75e-6670bd2af671

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory Set PrimeGap186
open Polynomial
set_option maxHeartbeats 1000000 in
theorem solution (F : ℚ[X]) (a d D n : ℕ) (y : ℕ → ℤ)
    (hd : F.natDegree ≤ d) (hD : 0 < D)
    (hy : ∀ i ≤ d, (y i : ℚ) = D * (2:ℚ)^n * F.eval ((a:ℚ)+i)) :
    let v := fun i : ℕ => if i < d then (fwdDiff (1:ℕ))^[i+1] y 0 else (0:ℤ)
    let step := fun z : ℕ → ℤ => fun i => if i < d then z i + z (i+1) else 0
    ∀ j : ℕ, (step^[j] v) 0 / (D:ℤ) =
      ⌊(2:ℚ)^n * (F.eval ((a:ℚ)+j+1) - F.eval ((a:ℚ)+j))⌋ := by
  intro v step
  let c := (D:ℚ) * 2^n
  let B := fun i : ℕ => (fwdDiff (1:ℚ))^[i] F.eval
  have nextB (i : ℕ) (x : ℚ) : B (i+1) x = B i (x+1) - B i x := by
    unfold B
    rw [Function.iterate_succ_apply']
    rfl
  have seed (i r : ℕ) (h : i+r ≤ d) :
      (((fwdDiff (1:ℕ))^[i] y r : ℤ) : ℚ) = c * B i ((a:ℚ)+r) := by
    induction i generalizing r with
    | zero => exact hy r (by omega)
    | succ i ih =>
      rw [Function.iterate_succ_apply', fwdDiff, Int.cast_sub, ih (r+1) (by omega),
        ih r (by omega), nextB, Nat.cast_add, Nat.cast_one, ← add_assoc, mul_sub]
  have zeroB (i : ℕ) (h : d ≤ i) : B (i+1) = 0 :=
    Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (by omega)
  have row (j i : ℕ) : ((step^[j] v i : ℤ) : ℚ) = c * B (i+1) ((a:ℚ)+j) := by
    induction j generalizing i with
    | zero =>
      change (v i : ℚ) = _
      unfold v
      split
      · exact seed (i+1) 0 (by omega)
      · rw [zeroB i (by omega), Pi.zero_apply, mul_zero, Int.cast_zero]
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      unfold step at *
      split
      · rw [Int.cast_add, ih i, ih (i+1), nextB (i+1), Nat.cast_succ, ← add_assoc]
        ring
      · rw [zeroB i (by omega), Pi.zero_apply, mul_zero, Int.cast_zero]
  intro j
  rw [← Rat.floor_intCast_div_natCast, row j 0, nextB]
  change ⌊(D * (2:ℚ)^n * (F.eval ((a:ℚ)+j+1) - F.eval ((a:ℚ)+j))) / D⌋ = _
  rw [mul_assoc, mul_div_cancel_left₀ _ (show (D:ℚ) ≠ 0 by exact_mod_cast hD.ne')]
