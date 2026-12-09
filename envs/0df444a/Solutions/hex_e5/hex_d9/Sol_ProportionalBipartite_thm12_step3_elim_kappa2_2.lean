-- Prove2me | solution 2 for ProportionalBipartite.thm12_step3_elim_kappa2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:47:48.399133+00:00
-- url     : https://prove2.me/submissions/019cdb53-aa6f-4790-bbdc-2640added544

import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams

theorem solution (k s_size a1 a2 w1 w2 : Nat)
    (hk : 3 ≤ k)
    (ha1 : a1 ≤ 2) (ha2 : a2 ≤ 2)
    (hw1 : w1 + a1 ≤ k) (hw2 : w2 + a2 ≤ k)
    (hU : 2 * k + w1 + w2 ≤ 2 * s_size)
    (hB1 : s_size + 2 * (k - a1 - w1) ≤ 2 * k - 3)
    (hB2 : s_size + 2 * (k - a2 - w2) ≤ 2 * k - 3) : False := by
  omega
