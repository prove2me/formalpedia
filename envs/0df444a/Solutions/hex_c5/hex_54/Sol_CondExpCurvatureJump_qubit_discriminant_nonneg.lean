-- Prove2me | solution 1 for CondExpCurvatureJump.qubit_discriminant_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T03:30:05.697764+00:00
-- url     : https://prove2.me/submissions/b516d963-bb67-495f-b2b8-a9ca9d9a7cdb

import Mathlib.Tactic
import Definitions.hex_08.hex_2c.Def_CondExpCurvatureJump_9RBRVW

open CondExpCurvatureJump

theorem solution (p q u v : Int)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (_hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) :
    (p - q) * (p - q) ≤ (p + q) * (p + q) - 4 * p * q * u := by
  have hu : u = 1 - v := by omega
  subst hu
  nlinarith [mul_nonneg (mul_nonneg hp hq) hv]
