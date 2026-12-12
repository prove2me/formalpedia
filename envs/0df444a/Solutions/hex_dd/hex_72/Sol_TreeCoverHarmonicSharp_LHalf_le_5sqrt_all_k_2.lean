-- Prove2me | solution 2 for TreeCoverHarmonicSharp.LHalf_le_5sqrt_all_k
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:10:52.75439+00:00
-- url     : https://prove2.me/submissions/84fa66b6-3cf2-4f9c-bf8e-2bd82e69fbfd

import Definitions.hex_59.hex_58.Def_TreeCoverHarmonicSharp_8QCSM9
import Theorems.hex_90.hex_b2.Thm_TreeCoverHarmonicSharp_LHalf_unfold
import Theorems.hex_c7.hex_9b.Thm_TreeCoverHarmonicSharp_bGrid_bound
import Theorems.hex_89.hex_b5.Thm_TreeCoverHarmonicSharp_base493_le
import Theorems.hex_f9.hex_e1.Thm_TreeCoverHarmonicSharp_half_matrix_inductive_step

open TreeCoverHarmonicSharp

theorem solution (k : Nat) (hk : 1 ≤ k) :
    LHalf k * LHalf k ≤ 25 * k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hsmall : k ≤ 493
    · exact base493_le k hk hsmall
    · have hbig : 494 ≤ k := by omega
      rw [LHalf_unfold k (by omega)]
      have hrec := ih ((k + 1) / 2) (by omega) (by omega)
      have hbg := (bGrid_bound (k / 2) (by omega)).1
      exact half_matrix_inductive_step k (LHalf ((k + 1) / 2)) (bGrid (k / 2)) hbig hrec hbg
