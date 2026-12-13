-- Prove2me | solution 1 for Erdos1056.chunk_20
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:16:05.458047+00:00
-- url     : https://prove2.me/submissions/654ca4bd-995b-414c-be36-ff1b69b317b2

import Definitions.hex_5f.hex_9a.Def_Erdos1056
import Theorems.hex_b7.hex_74.Thm_Erdos1056_prodTree_Ico

open Finset

theorem solution : (∏ x ∈ Ico 13849368 14897944, x) % 34614961 = 13361545 := by
  rw [Erdos1056.prodTree_Ico 34614961 14 (by decide) (by decide)]
  decide +kernel
