-- Prove2me | solution 1 for Erdos1056.chunk_17
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:15:49.981583+00:00
-- url     : https://prove2.me/submissions/e40a5a9a-7270-4ef8-a14e-2158ecced3ca

import Definitions.hex_5f.hex_9a.Def_Erdos1056
import Theorems.hex_b7.hex_74.Thm_Erdos1056_prodTree_Ico

open Finset

theorem solution : (∏ x ∈ Ico 11684542 12733118, x) % 34614961 = 24340749 := by
  rw [Erdos1056.prodTree_Ico 34614961 14 (by decide) (by decide)]
  decide +kernel
