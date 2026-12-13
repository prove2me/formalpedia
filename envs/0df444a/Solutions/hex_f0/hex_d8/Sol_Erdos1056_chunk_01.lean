-- Prove2me | solution 1 for Erdos1056.chunk_01
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:14:31.440082+00:00
-- url     : https://prove2.me/submissions/cac0b632-1310-4e78-94bf-a0ad91286b97

import Definitions.hex_5f.hex_9a.Def_Erdos1056
import Theorems.hex_b7.hex_74.Thm_Erdos1056_prodTree_Ico

open Finset

theorem solution : (∏ x ∈ Ico 45567 291445, x) % 34614961 = 1 := by
  rw [Erdos1056.prodTree_Ico 34614961 14 (by decide) (by decide)]
  decide +kernel
