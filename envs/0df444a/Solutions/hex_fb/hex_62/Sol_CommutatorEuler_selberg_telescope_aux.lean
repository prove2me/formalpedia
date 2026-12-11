-- Prove2me | solution 1 for CommutatorEuler.selberg_telescope_aux
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:13:40.046591+00:00
-- url     : https://prove2.me/submissions/909c6369-c738-4497-b8da-ddfd5e029e08

import Definitions.hex_a6.hex_4b.Def_CommutatorEuler_824AEH

open CommutatorEuler

theorem solution (d j : Nat) (h : j ≤ d + 2) :
    ∀ k : Nat, selbergNum d j k * (d + 2 - j + k) = (d + 2 - j) * selbergDen d j k := by
  intro k
  induction k with
  | zero =>
    simp [selbergNum, selbergDen]
  | succ k ih =>
    simp only [selbergNum, selbergDen]
    have hstep : d + 3 - j + k = d + 2 - j + k + 1 := by omega
    have hstep2 : d + 2 - j + (k + 1) = d + 2 - j + k + 1 := by omega
    rw [hstep, hstep2]
    calc
      selbergNum d j k * (d + 2 - j + k) * (d + 2 - j + k + 1)
        = (d + 2 - j) * selbergDen d j k * (d + 2 - j + k + 1) := by rw [ih]
      _ = (d + 2 - j) * (selbergDen d j k * (d + 2 - j + k + 1)) := by rw [Nat.mul_assoc]
