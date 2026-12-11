-- Prove2me | solution 1 for BarbaEhlichWojtas.zEval_zNorm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:48:02.65923+00:00
-- url     : https://prove2.me/submissions/a0d8ba5e-5ddc-4d5b-af27-b1cc96c13503

import Definitions.hex_65.hex_e5.Def_BarbaEhlichWojtasOrthogonal_9T1S2J

open BarbaEhlichWojtas BarbaEhlichWojtas.PExpr

theorem solution (a : ZPair) : zEval (zNorm a) = zEval a := by
  unfold zNorm zEval
  cases h : Nat.ble a.neg a.pos
  · have hlt : a.pos < a.neg := Nat.lt_of_not_le (by intro hle; have := Nat.ble_eq.mpr hle; rw [h] at this; cases this)
    have h1 : ((a.neg - a.pos : Nat) : Int) = (a.neg : Int) - (a.pos : Int) := Int.ofNat_sub (by omega)
    simp [h1]; omega
  · have hle : a.neg ≤ a.pos := Nat.ble_eq.mp h
    have h1 : ((a.pos - a.neg : Nat) : Int) = (a.pos : Int) - (a.neg : Int) := Int.ofNat_sub hle
    simp [h1]
