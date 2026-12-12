-- Prove2me | solution 1 for StabilizerExtentGeometry.dual_d3_pair_witness_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:03:13.229235+00:00
-- url     : https://prove2.me/submissions/a4a07441-fe93-45f7-98e6-936655ee5bf3

import Definitions.hex_12.hex_45.Def_StabilizerExtentGeometry_83JB5A
import Theorems.hex_28.hex_3c.Thm_StabilizerExtentGeometry_mul_sq_expand

open StabilizerExtentGeometry

theorem solution :
    ∀ m : Nat, 1 ≤ m → 3 * (m * m) ≤ 4 * 3 ^ (m - 1) := by
  intro m hm
  match m with
  | 0 => contradiction
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | k + 4 =>
    have ih : 3 * ((k + 3) * (k + 3)) ≤ 4 * 3 ^ (k + 2) :=
      solution (k + 3) (by omega)
    have hstep : 3 * ((k + 4) * (k + 4)) ≤ 3 * (3 * ((k + 3) * (k + 3))) := by
      rw [mul_sq_expand k 4, mul_sq_expand k 3]
      omega
    have hpow : 4 * 3 ^ (k + 4 - 1) = 3 * (4 * 3 ^ (k + 2)) := by
      have hs : k + 4 - 1 = (k + 2) + 1 := by omega
      rw [hs, Nat.pow_succ]; omega
    omega
