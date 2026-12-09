-- Prove2me | solution 1 for CirculantCompanionCore.lminus_det_even
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:42:58.101385+00:00
-- url     : https://prove2.me/submissions/127284e5-310c-45e8-977f-1110fa87c579

import Definitions.hex_15.hex_ef.Def_CirculantCompanionSNFCore_8K59M6

open CirculantCompanionCore

theorem solution (L : Nat) :
    (2 * L) * (2 * L) = 4 * (L * L) := by
  calc
    (2 * L) * (2 * L) = 2 * (L * (2 * L)) := Nat.mul_assoc 2 L (2 * L)
    _ = 2 * (2 * (L * L)) := by rw [Nat.mul_left_comm L 2 L]
    _ = (2 * 2) * (L * L) := (Nat.mul_assoc 2 2 (L * L)).symm
    _ = 4 * (L * L) := rfl
