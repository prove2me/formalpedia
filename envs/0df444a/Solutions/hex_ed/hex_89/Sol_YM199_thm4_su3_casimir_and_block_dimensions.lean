-- Prove2me | solution 1 for YM199.thm4_su3_casimir_and_block_dimensions
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:23:24.152194+00:00
-- url     : https://prove2.me/submissions/81e5bfbe-36cb-4d29-9f04-58b76a5c7078

import Theorems.hex_74.hex_89.Thm_YM199_lt_of_add_witness

open YM199

theorem solution :
    (3 * 3 - 1 = 8) /\
    (6 * 3 = 18) /\
    (2 * (3 - 1) * (3 + 2) = 20) /\
    (8 < 18) /\
    (18 < 20) /\
    (6 + 3 * 4 = 18) :=
  And.intro rfl (And.intro rfl (And.intro rfl
  (And.intro (lt_of_add_witness 9 rfl)
  (And.intro (lt_of_add_witness 1 rfl) rfl))))
