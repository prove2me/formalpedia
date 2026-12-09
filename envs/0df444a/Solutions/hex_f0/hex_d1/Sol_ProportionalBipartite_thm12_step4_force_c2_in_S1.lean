-- Prove2me | solution 1 for ProportionalBipartite.thm12_step4_force_c2_in_S1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T14:47:19.687294+00:00
-- url     : https://prove2.me/submissions/31d49a2a-3317-4c60-a350-d6cf7c135d84

import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams

theorem solution (k s1_size a1 w1 : Nat)
    (hk : 3 ≤ k)
    (ha1 : a1 ≤ 2)
    (hw1 : w1 + a1 ≤ k)
    (hU : k + w1 ≤ s1_size)
    (hB : s1_size + (k - a1 - w1) ≤ 2 * k - 3) : False := by omega
