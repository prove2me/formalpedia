-- Prove2me | solution 1 for Erdos1056.chunk_24
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:16:06.449088+00:00
-- url     : https://prove2.me/submissions/aa9910ff-7ca5-47cd-827e-c093cc940537

import Definitions.hex_5f.hex_9a.Def_Erdos1056
import Theorems.hex_b7.hex_74.Thm_Erdos1056_prodTree_Ico

open Finset

theorem solution : (∏ x ∈ Ico 18043672 18784811, x) % 34614961 = 16881527 := by
  rw [Erdos1056.prodTree_Ico 34614961 14 (by decide) (by decide)]
  decide +kernel
