-- Prove2me | solution 1 for CoolingCodesOptimalBounds.T01_left_branch_monotone
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T23:42:02.765535+00:00
-- url     : https://prove2.me/submissions/3af6e4c7-ff38-4746-a3c8-a36e35e54b1d

import Definitions.hex_fe.hex_ce.Def_CoolingCodesCert_8QF96M

open CoolingCodesOptimalBounds

theorem solution (w q x : Nat) (hw : 4 ≤ w) (hq : q ≤ x / (w - 1)) :
    x - (x / (w - 1)) * (w - 1) ≤ intervalDist w q x := by
  unfold intervalDist
  have h2 : q * (w - 1) ≤ (x / (w - 1)) * (w - 1) := Nat.mul_le_mul_right _ hq
  have h1 : q * (w - 2) ≤ q * (w - 1) := Nat.mul_le_mul_left _ (by omega)
  have h4 : (x / (w - 1)) * (w - 1) ≤ x := Nat.div_mul_le_self _ _
  split <;> (try split) <;> omega
