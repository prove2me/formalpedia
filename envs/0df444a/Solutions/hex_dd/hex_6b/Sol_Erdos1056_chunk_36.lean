-- Prove2me | solution 1 for Erdos1056.chunk_36
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:17:08.92664+00:00
-- url     : https://prove2.me/submissions/eb0a5d35-ae82-4e5a-b78f-ca7174b76c79

import Definitions.hex_5f.hex_9a.Def_Erdos1056
import Theorems.hex_b7.hex_74.Thm_Erdos1056_prodTree_Ico

open Finset

theorem solution : (∏ x ∈ Ico 27956973 29005549, x) % 34614961 = 11607184 := by
  rw [Erdos1056.prodTree_Ico 34614961 14 (by decide) (by decide)]
  decide +kernel
