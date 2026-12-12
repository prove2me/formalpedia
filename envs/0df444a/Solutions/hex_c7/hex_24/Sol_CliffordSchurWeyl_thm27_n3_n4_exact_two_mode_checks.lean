-- Prove2me | solution 1 for CliffordSchurWeyl.thm27_n3_n4_exact_two_mode_checks
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:34:09.731521+00:00
-- url     : https://prove2.me/submissions/082dd2fc-0748-484f-9251-d5ccc7938451

import Definitions.hex_b0.hex_a9.Def_CliffordSchurWeyl_99ETTD

open CliffordSchurWeyl

theorem solution :
    (25 * 47 + 8 * 53 = 533 * 3) ∧ (33 * 63 = 693 * 3) ∧
    (25 * 13 + 8 * (-5) = 19 * 15) ∧ (33 * 45 = 99 * 15) ∧
    (25 * 47 * 13 + 8 * 53 * (-5) = 877 * 15) ∧ (33 * 63 * 45 = 6237 * 15) ∧
    (39 * 191 + 16 * 203 = 10697) ∧ (55 * 255 = 14025) ∧
    (39 * 253 + 16 * 141 = 1347 * 9) ∧ (55 * 765 = 4675 * 9) := by
  decide
