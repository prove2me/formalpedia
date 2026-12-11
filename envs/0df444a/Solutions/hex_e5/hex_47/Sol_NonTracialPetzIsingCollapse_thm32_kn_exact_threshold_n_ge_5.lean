-- Prove2me | solution 1 for NonTracialPetzIsingCollapse.thm32_kn_exact_threshold_n_ge_5
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:02:58.345853+00:00
-- url     : https://prove2.me/submissions/57c256a3-0441-47a8-8aae-bbbf6682847c

import Definitions.hex_19.hex_4f.Def_NonTracialPetzIsingCollapse_9S0RHX

open NonTracialPetzIsingCollapse

theorem solution (n : Int) :
    2 * (n - 2) * (n - 2) - (n - 1) * (n - 1) = (n - 3) * (n - 3) - 2 := by
  grind
