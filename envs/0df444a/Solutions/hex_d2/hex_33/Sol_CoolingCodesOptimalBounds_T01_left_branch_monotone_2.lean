-- Prove2me | solution 2 for CoolingCodesOptimalBounds.T01_left_branch_monotone
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:43:37.284552+00:00
-- url     : https://prove2.me/submissions/feb89129-48d3-48c7-ae2f-c99762daa56b

import Definitions.hex_fe.hex_ce.Def_CoolingCodesCert_8QF96M

open CoolingCodesOptimalBounds

theorem solution (w q x : Nat) (hw : 4 ≤ w) (hq : q ≤ x / (w - 1)) :
    x - (x / (w - 1)) * (w - 1) ≤ intervalDist w q x := by
  have hpos : 0 < w - 1 := by omega
  have hdiv : (w - 1) * (x / (w - 1)) + x % (w - 1) = x := Nat.div_add_mod x (w - 1)
  have hp_le : (x / (w - 1)) * (w - 1) ≤ x := by
    rw [Nat.mul_comm]
    omega
  have hq_le_p : q * (w - 1) ≤ (x / (w - 1)) * (w - 1) := Nat.mul_le_mul_right (w - 1) hq
  have hq2_le_q1 : q * (w - 2) ≤ q * (w - 1) := Nat.mul_le_mul_left q (by omega)
  unfold intervalDist
  have hnotlt : ¬(x < q * (w - 2)) := by omega
  simp only [hnotlt, ↓reduceIte]
  cases Nat.decLt (q * (w - 1)) x with
  | isTrue hlt =>
    simp only [hlt, ↓reduceIte]
    omega
  | isFalse hge =>
    simp only [hge, ↓reduceIte]
    omega
