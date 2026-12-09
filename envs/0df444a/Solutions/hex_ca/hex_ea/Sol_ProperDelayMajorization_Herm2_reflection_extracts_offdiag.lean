-- Prove2me | solution 1 for ProperDelayMajorization.Herm2.reflection_extracts_offdiag
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:18:28.945041+00:00
-- url     : https://prove2.me/submissions/8140bf9d-98ab-4243-bce5-e187b9ad78f6

import Definitions.hex_4d.hex_2c.Def_ProperDelayMajorization_9ZSVFM

open ProperDelayMajorization ProperDelayMajorization.GInt ProperDelayMajorization.Herm2 GInt Herm2

theorem solution (Q : Herm2) :
    Q.reflectionDiff = ⟨0, 0, GInt.scale 2 Q.b⟩ := by
  dsimp only [reflectionDiff, GInt.sub, GInt.scale]
  congr 1
  · omega
  · omega
  · congr 1 <;> omega
