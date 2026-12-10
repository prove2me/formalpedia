-- Prove2me | solution 1 for HypergraphSreChasm.n7_crossing_sign_low_alpha
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T17:49:59.715098+00:00
-- url     : https://prove2.me/submissions/fc80b163-87ef-465d-acce-cf593bb82005

import Definitions.hex_6b.hex_cd.Def_HypergraphSreChasm_8HBTXD

open HypergraphSreChasm

theorem solution (a b : Int) (ha : 0 < a) (hab : a < b) (h32 : b < 32 * a) :
    a * (b - a) * (b - 32 * a) < 0 := by
  have h1 : 0 < b - a := by omega
  have h2 : 0 < 32 * a - b := by omega
  have h3 : 0 < a * (b - a) := Int.mul_pos ha h1
  have h4 : 0 < a * (b - a) * (32 * a - b) := Int.mul_pos h3 h2
  have h5 : a * (b - a) * (b - 32 * a) = -(a * (b - a) * (32 * a - b)) := by grind
  omega
