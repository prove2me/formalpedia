-- Prove2me | solution 1 for NonTracialPetzIsingCollapse.thm13_harmonic_healing_requires_b_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:58:19.73096+00:00
-- url     : https://prove2.me/submissions/08f3b05b-5f7c-4054-8d9d-743b81b67008

import Definitions.hex_19.hex_4f.Def_NonTracialPetzIsingCollapse_9S0RHX

open NonTracialPetzIsingCollapse

theorem solution (b u s : Int) (hu : u ≠ 0)
    (h : h01Num b b u s 1 = 0) : b = 0 := by
  unfold h01Num at h
  have h2 : 2 * b * u = 0 := by grind
  rcases Int.mul_eq_zero.mp h2 with h0 | h0
  · omega
  · exact absurd h0 hu
