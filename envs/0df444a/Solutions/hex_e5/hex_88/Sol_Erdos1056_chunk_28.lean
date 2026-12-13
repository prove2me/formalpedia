-- Prove2me | solution 1 for Erdos1056.chunk_28
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:16:52.122206+00:00
-- url     : https://prove2.me/submissions/b38f17a4-97e2-426a-b160-a56b3d3a17d1

import Definitions.hex_5f.hex_9a.Def_Erdos1056
import Theorems.hex_b7.hex_74.Thm_Erdos1056_prodTree_Ico

open Finset

theorem solution : (∏ x ∈ Ico 19969552 21018128, x) % 34614961 = 4186371 := by
  rw [Erdos1056.prodTree_Ico 34614961 14 (by decide) (by decide)]
  decide +kernel
