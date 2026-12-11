-- Prove2me | solution 2 for AllRLorentzKKTHamming.plotkin_even_r_clique_free_lemma
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:48:33.597139+00:00
-- url     : https://prove2.me/submissions/8d938543-f52b-45e8-ac04-8f45e5e374a9

import Definitions.hex_e7.hex_09.Def_AllRLorentzKKTHamming_89GTTT

open AllRLorentzKKTHamming

theorem solution (t k sum_d : Int) (_ht : 1 ≤ t)
    (hplotkin : sum_d ≤ t * (t + 1) * k)
    (hlower : t * (t + 1) * k < sum_d) :
    False := by
  omega
