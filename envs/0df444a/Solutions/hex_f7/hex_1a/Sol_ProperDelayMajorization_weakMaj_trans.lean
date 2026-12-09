-- Prove2me | solution 1 for ProperDelayMajorization.weakMaj_trans
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:16:01.934566+00:00
-- url     : https://prove2.me/submissions/7d6af1ab-ba25-4a58-8a89-7358460cd64e

import Definitions.hex_4d.hex_2c.Def_ProperDelayMajorization_9ZSVFM

open ProperDelayMajorization ProperDelayMajorization.GInt ProperDelayMajorization.Herm2 GInt Herm2

theorem solution (m : Nat) {x y z : List Int}
    (h1 : WeakMaj m x y) (h2 : WeakMaj m y z) : WeakMaj m x z := by
  intro r hr
  exact Int.le_trans (h1 r hr) (h2 r hr)
