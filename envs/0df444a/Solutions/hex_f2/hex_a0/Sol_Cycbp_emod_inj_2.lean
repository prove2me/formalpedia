-- Prove2me | solution 2 for Cycbp.emod_inj
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:10:57.693778+00:00
-- url     : https://prove2.me/submissions/2d2e1c70-15b1-48f8-b1ee-a14fd9fac7a1

import Definitions.hex_88.hex_46.Def_Cycbp_ChordBase

open Cycbp
set_option linter.unusedSimpArgs false
open SimpleGraph
universe u
variable {k : ℕ}

/-- Inside one window of `k` consecutive integers, `cv` is injective. -/
theorem solution (hk : 0 < k) {lo x y : ℤ} (hx0 : lo ≤ x) (hx1 : x < lo + k) (hy0 : lo ≤ y)
    (hy1 : y < lo + k) (h : x % k = y % k) : x = y := by
  have ex := Int.emod_add_mul_ediv x k
  have ey := Int.emod_add_mul_ediv y k
  rcases lt_trichotomy (x / k) (y / k) with hl | hl | hl
  · have : (k : ℤ) * (x / k + 1) ≤ k * (y / k) := mul_le_mul_of_nonneg_left (by omega) (by omega)
    rw [mul_add, mul_one] at this
    have h1 := Int.emod_nonneg x (show (k : ℤ) ≠ 0 by omega)
    have h2 := Int.emod_lt_of_pos y (show (0 : ℤ) < k by omega)
    omega
  · rw [hl] at ex
    omega
  · have : (k : ℤ) * (y / k + 1) ≤ k * (x / k) := mul_le_mul_of_nonneg_left (by omega) (by omega)
    rw [mul_add, mul_one] at this
    have h1 := Int.emod_nonneg y (show (k : ℤ) ≠ 0 by omega)
    have h2 := Int.emod_lt_of_pos x (show (0 : ℤ) < k by omega)
    omega
