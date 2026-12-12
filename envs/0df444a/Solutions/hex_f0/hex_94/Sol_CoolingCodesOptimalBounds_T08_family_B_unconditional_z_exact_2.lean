-- Prove2me | solution 2 for CoolingCodesOptimalBounds.T08_family_B_unconditional_z_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:45:24.146048+00:00
-- url     : https://prove2.me/submissions/5d3450b9-b8a9-4a01-82b2-be4743d83e1f

import Definitions.hex_fe.hex_ce.Def_CoolingCodesCert_8QF96M

open CoolingCodesOptimalBounds

theorem solution (w ell : Nat) (hw : 5 ≤ w) (hl1 : 1 ≤ ell) (hl3 : 3 * ell ≤ w - 2) :
    zClosedForm w (ell * w) = ell := by
  have hpos : 0 < w - 1 := by omega
  have hx : ell * w = ell * (w - 1) + ell := by
    have hw1 : (w - 1) + 1 = w := by omega
    calc ell * w = ell * ((w - 1) + 1) := by rw [hw1]
      _ = ell * (w - 1) + ell * 1 := Nat.mul_add ell (w - 1) 1
      _ = ell * (w - 1) + ell := by rw [Nat.mul_one]
  have hrem_lt : ell < w - 1 := by omega
  have hdiv : ell * w / (w - 1) = ell := by
    rw [hx, Nat.mul_comm ell (w - 1), Nat.mul_add_div hpos, Nat.div_eq_of_lt hrem_lt, Nat.add_zero]
  dsimp [zClosedForm]
  rw [hdiv]
  have hleft : ell * w - ell * (w - 1) = ell := by omega
  have hright : (ell + 1) * (w - 2) - ell * w = w - 2 - 2 * ell := by
    have h1 : (ell + 1) * (w - 2) = ell * (w - 2) + (w - 2) := by rw [Nat.add_mul, Nat.one_mul]
    have h2 : ell * (w - 2) + 2 * ell = ell * w := by
      have hw2 : (w - 2) + 2 = w := by omega
      calc ell * (w - 2) + 2 * ell
          = ell * (w - 2) + ell * 2 := by rw [Nat.mul_comm 2 ell]
        _ = ell * ((w - 2) + 2) := (Nat.mul_add ell (w - 2) 2).symm
        _ = ell * w := by rw [hw2]
    omega
  rw [hleft, hright]
  exact Nat.min_eq_left (by omega)
