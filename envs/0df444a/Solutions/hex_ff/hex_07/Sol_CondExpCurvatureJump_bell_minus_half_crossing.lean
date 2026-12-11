-- Prove2me | solution 1 for CondExpCurvatureJump.bell_minus_half_crossing
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:30:40.165672+00:00
-- url     : https://prove2.me/submissions/1c8b51ce-d4e3-4815-8290-ba305c7e033e

import Definitions.hex_08.hex_2c.Def_CondExpCurvatureJump_9RBRVW

open CondExpCurvatureJump

theorem solution :
    (∀ d : Int, 2 ≤ d → (-3 * (d - 2) < -2 * d ↔ 7 ≤ d)) ∧
    (-3 * (6 - 2 : Int) = -2 * 6) ∧
    (∀ d : Int, 2 ≤ d → -3 * d < -3 * (d - 2)) := by
  refine ⟨?_, by omega, ?_⟩
  · intro d hd; omega
  · intro d hd; omega
