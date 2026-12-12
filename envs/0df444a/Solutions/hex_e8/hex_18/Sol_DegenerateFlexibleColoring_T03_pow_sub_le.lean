-- Prove2me | solution 1 for DegenerateFlexibleColoring.T03_pow_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:46:46.694793+00:00
-- url     : https://prove2.me/submissions/0a646899-84ab-4865-90e3-9b63fa9220db

import Definitions.hex_27.hex_d0.Def_DegenerateFlexibleColoringCert_90NT7R

open DegenerateFlexibleColoring

theorem solution (M ell : Nat) :
    powNat (M - 1) ell ≤ powNat M ell := by
  induction ell with
  | zero => exact Nat.le_refl 1
  | succ n ih =>
    simp only [powNat]
    exact Nat.mul_le_mul (Nat.sub_le M 1) ih
