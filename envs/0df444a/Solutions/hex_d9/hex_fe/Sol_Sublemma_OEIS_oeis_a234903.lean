-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a234903
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:57:03.748483+00:00
-- url     : https://prove2.me/submissions/2c3dfb76-eca7-454e-ad55-7edad3bac34b

import Mathlib
import Definitions.hex_ee.hex_ac.Def_Sublemma_Rem_oeis_a234903

set_option autoImplicit false

open Problem
open PowerSeries

namespace Problem

-- Same argument as the merged proof by @Genbox: the radii repeat with period 6, the
-- i-th nonzero half circle is number 6 * (i / 5) + i % 5, and a(m + 1) - a(m) has period 5.

lemma radius_mul (q r : ℕ) : radius (6 * q + r) = radius r := by
  have hc : ∀ k, ctr place (k + 6) = ctr place k := fun k => by unfold ctr; congr 2; omega
  have hs : ∀ k, start (ctr place) 2 (k + 6) = start (ctr place) 2 k := by
    intro k
    induction k with
    | zero => decide
    | succ k ih => exact congr(2 * $(hc k) - $ih)
  induction q with
  | zero => simp
  | succ q ih => rw [← ih, mul_add, add_right_comm]; simp only [radius, hc, hs]

def d (m : ℕ) : ℤ := if m % 5 = 2 then 2 else if m % 5 % 4 = 0 then 4 else 7

lemma r_eq (m : ℕ) : radius (nz (2 * m)) + radius (nz (2 * m + 1)) = d m := by
  have h : ∀ j < 5, radius j ≠ 0 := by decide
  have c6 : ∀ q, Nat.count (fun k => radius k ≠ 0) (6 * q) = 5 * q := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [mul_add, Nat.count_add, ih]
      simp only [radius_mul]
      rw [show Nat.count (fun k => radius k ≠ 0) 6 = 5 by decide]
      ring
  have hn : ∀ i, radius (nz i) = radius (i % 5) := fun i => by
    have hp := Nat.nth_count (p := fun k => radius k ≠ 0) (n := 6 * (i / 5) + i % 5)
      (by rw [radius_mul]; exact h _ (Nat.mod_lt _ (by norm_num)))
    rw [Nat.count_add, c6] at hp
    simp only [radius_mul] at hp
    rw [Nat.count_of_forall fun j hj => h j (by omega), Nat.div_add_mod] at hp
    rw [nz, hp, radius_mul]
  rw [hn, hn, d]
  have : m % 5 < 5 := Nat.mod_lt _ (by norm_num)
  have h2 : (2 * m) % 5 = 2 * (m % 5) % 5 := by omega
  have h3 : (2 * m + 1) % 5 = (2 * (m % 5) + 1) % 5 := by omega
  rw [h2, h3]
  interval_cases m % 5 <;> decide

open PowerSeries in
theorem main_aux :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
        ((1 - X) * (1 - X ^ 5)) =
      X * (4 * X ^ 4 + 7 * X ^ 3 + 2 * X ^ 2 + 7 * X + 4) := by
  have h : ∀ m, (a (m + 1) : ℚ) = a m + d m := fun m => by
    rw [← r_eq]; simp [a, mul_add, Finset.sum_range_succ, add_assoc]
  have hX : (1 - X) * (1 - X ^ 5) = (1 - X ^ 1 - X ^ 5 + X ^ 6 : PowerSeries ℚ) := by ring
  have hR : X * (4 * X ^ 4 + 7 * X ^ 3 + 2 * X ^ 2 + 7 * X + 4) = (C (4:ℚ) * X ^ 5 + C 7 * X ^ 4 + C 2 * X ^ 3 + C 7 * X ^ 2 + C 4 * X ^ 1 : PowerSeries ℚ) := by
    simp only [map_ofNat]; ring
  rw [hX, hR]
  ext m
  simp only [mul_add, mul_sub, mul_one, map_add, map_sub, coeff_mul_X_pow', coeff_mk]
  have a0 : a 0 = 0 := by simp [a]
  rcases m with _ | _ | _ | _ | _ | _ | m <;> simp [h, d, a0]
  split_ifs <;> simp [*]

end Problem

theorem solution :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
        ((1 - X) * (1 - X ^ 5)) =
      X * (4 * X ^ 4 + 7 * X ^ 3 + 2 * X ^ 2 + 7 * X + 4) := by
  exact Problem.main_aux
