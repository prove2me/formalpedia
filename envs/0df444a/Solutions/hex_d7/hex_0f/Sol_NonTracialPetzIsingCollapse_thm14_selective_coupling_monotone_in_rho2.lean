-- Prove2me | solution 1 for NonTracialPetzIsingCollapse.thm14_selective_coupling_monotone_in_rho2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:58:31.041358+00:00
-- url     : https://prove2.me/submissions/9208283e-70da-4cc8-b49b-09fd928dc10c

import Definitions.hex_19.hex_4f.Def_NonTracialPetzIsingCollapse_9S0RHX

open NonTracialPetzIsingCollapse

theorem solution (r1 r2 : Int) :
    (r1 - 1) * (r2 + 1) < (r2 - 1) * (r1 + 1) ↔ r1 < r2 := by
  have hident : (r2 - 1) * (r1 + 1) - (r1 - 1) * (r2 + 1) = 2 * (r2 - r1) := by grind
  omega
