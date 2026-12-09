-- Prove2me | solution 2 for ProportionalBipartite.thm12_step4_force_c2_in_S1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:48:00.235556+00:00
-- url     : https://prove2.me/submissions/8609bac5-aed1-4e7d-a502-fc2c019722b5

import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams

theorem solution (k s1_size a1 w1 : Nat)
    (hk : 3 ≤ k)
    (ha1 : a1 ≤ 2)
    (hw1 : w1 + a1 ≤ k)
    (hU : k + w1 ≤ s1_size)
    (hB : s1_size + (k - a1 - w1) ≤ 2 * k - 3) : False := by
  omega
