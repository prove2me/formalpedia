-- Prove2me | solution 1 for AllRLorentzKKTHamming.plotkin_even_r_clique_free_lemma
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T20:44:55.728193+00:00
-- url     : https://prove2.me/submissions/df878277-0ed5-4d76-98aa-cd5e294158a4

import Definitions.hex_e7.hex_09.Def_AllRLorentzKKTHamming_89GTTT

open AllRLorentzKKTHamming
theorem solution (t k sum_d : Int) (_ht : 1 ≤ t)
    (hplotkin : sum_d ≤ t * (t + 1) * k)
    (hlower : t * (t + 1) * k < sum_d) :
    False := by
  first
    | decide
    | omega
    | (intros; decide)
    | (intros; omega)
    | grind
    | (intros; simp only []; decide)
    | (simp only []; decide +kernel)
    | decide +kernel
    | (intros; grind)
