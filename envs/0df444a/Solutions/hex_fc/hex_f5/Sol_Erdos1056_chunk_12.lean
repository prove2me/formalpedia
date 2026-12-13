-- Prove2me | solution 1 for Erdos1056.chunk_12
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:15:18.547387+00:00
-- url     : https://prove2.me/submissions/5786f067-045e-482f-8e35-d91aafdff167

import Definitions.hex_5f.hex_9a.Def_Erdos1056
import Theorems.hex_b7.hex_74.Thm_Erdos1056_prodTree_Ico

open Finset

theorem solution : (∏ x ∈ Ico 7864256 8912832, x) % 34614961 = 20439486 := by
  rw [Erdos1056.prodTree_Ico 34614961 14 (by decide) (by decide)]
  decide +kernel
