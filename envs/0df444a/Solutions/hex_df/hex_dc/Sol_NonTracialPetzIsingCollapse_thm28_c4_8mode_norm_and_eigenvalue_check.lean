-- Prove2me | solution 1 for NonTracialPetzIsingCollapse.thm28_c4_8mode_norm_and_eigenvalue_check
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:02:07.964612+00:00
-- url     : https://prove2.me/submissions/8129af2c-86f3-4d7b-bca2-78f0154a3a76

import Definitions.hex_19.hex_4f.Def_NonTracialPetzIsingCollapse_9S0RHX

open NonTracialPetzIsingCollapse

theorem solution :
    (2 * 4 + 4 * 3 + 2 * 2 : Int) = 24 ∧
    4 * 1 * 3 = 2 * 3 * 2 ∧
    2 * 1 * 6 = 2 * 3 * 2 := by
  decide
