-- Prove2me | solution 1 for Erdos1056.chunk_34
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:17:08.806362+00:00
-- url     : https://prove2.me/submissions/7b0d6af9-b5e5-457b-9326-34a5470abe3a

import Definitions.hex_5f.hex_9a.Def_Erdos1056
import Theorems.hex_b7.hex_74.Thm_Erdos1056_prodTree_Ico

open Finset

theorem solution : (∏ x ∈ Ico 25859821 26908397, x) % 34614961 = 29451410 := by
  rw [Erdos1056.prodTree_Ico 34614961 14 (by decide) (by decide)]
  decide +kernel
