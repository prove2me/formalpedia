-- Prove2me | solution 1 for seed_bb1_twin_candidate_count_bounded
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T02:11:18.564475+00:00
-- url     : https://prove2.me/submissions/df0c0d16-03d0-4ec0-b7d3-14a5172ed76c

import Mathlib
import Definitions.hex_ff.hex_cd.Def_seed_bb1_progress_core
open SeedBB1Progress

theorem solution (K : Nat) (hk : K ≤ 5) :
    ∃ X : Nat, K ≤ candidateCount X := by
  refine ⟨12, ?_⟩
  have : candidateCount 12 = 5 := by decide +kernel
  omega
