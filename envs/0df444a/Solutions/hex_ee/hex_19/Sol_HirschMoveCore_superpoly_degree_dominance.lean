-- Prove2me | solution 1 for HirschMoveCore.superpoly_degree_dominance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T06:23:11.794315+00:00
-- url     : https://prove2.me/submissions/bac80e21-133e-4fa8-a547-40e2cf9b1ccd

import Definitions.hex_3d.hex_8a.Def_HirschMoveCore_9EYT22
import Theorems.hex_8e.hex_04.Thm_HirschMoveCore_npow_pow2
import Theorems.hex_1a.hex_70.Thm_HirschMoveCore_pow2_strict_mono

open HirschMoveCore

theorem solution (r k : Nat) (h : k + 1 ≤ r) :
    npow (pow2 r) k < pow2 (r * r) := by
  rw [npow_pow2]
  apply pow2_strict_mono
  have hr : 0 < r := by omega
  have hlt : k < r := by omega
  have hmul : r * k < r * r := Nat.mul_lt_mul_of_pos_left hlt hr
  exact hmul
