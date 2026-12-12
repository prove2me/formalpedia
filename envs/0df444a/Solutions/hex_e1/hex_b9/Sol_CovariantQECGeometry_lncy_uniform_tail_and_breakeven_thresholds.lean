-- Prove2me | solution 1 for CovariantQECGeometry.lncy_uniform_tail_and_breakeven_thresholds
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:57:10.792105+00:00
-- url     : https://prove2.me/submissions/212c75bc-5fe8-422f-b3f9-415fa01f4e1a

import Definitions.hex_d1.hex_b2.Def_CovariantQECGeometry_9BFTV5

open CovariantQECGeometry

theorem solution (g d : Int) (hg : 0 < g) (hgd : g < d) :
    2 * d ^ 2 + (d - g) ^ 2 < 3 * d ^ 2
    ∧ (5 * g < 2 * d → 5 * g ^ 2 < 2 * g * d)
    ∧ (7 * g < 2 * d → 7 * g ^ 2 < 2 * g * d) := by
  have h1 : 0 < g * (2 * d - g) := Int.mul_pos hg (by omega)
  refine ⟨by grind, ?_, ?_⟩
  · intro h
    have : 0 < g * (2 * d - 5 * g) := Int.mul_pos hg (by omega)
    grind
  · intro h
    have : 0 < g * (2 * d - 7 * g) := Int.mul_pos hg (by omega)
    grind
