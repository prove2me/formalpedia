-- Prove2me | solution 3 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_s32
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-17T19:00:41.687934+00:00
-- url     : https://prove2.me/submissions/e8dc40bb-12a1-46f1-a9dd-b2efe8ee5ba7

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_bf.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k0776
import Theorems.hex_93.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k0777
import Theorems.hex_12.hex_b0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k0778
import Theorems.hex_23.hex_c4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k0779
import Theorems.hex_98.hex_67.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k0780
import Theorems.hex_93.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k0781
import Theorems.hex_69.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k0782
import Theorems.hex_2b.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k0783
import Theorems.hex_af.hex_f9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k0784
import Theorems.hex_99.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k0785
import Theorems.hex_56.hex_67.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k0786
import Theorems.hex_eb.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k0787
import Theorems.hex_d3.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k0788
import Theorems.hex_3c.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k0789
import Theorems.hex_5b.hex_9d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k0790
import Theorems.hex_89.hex_98.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k0791
import Theorems.hex_b6.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k0792
import Theorems.hex_c6.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k0793
import Theorems.hex_fc.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k0794
import Theorems.hex_8d.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k0795
import Theorems.hex_77.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k0796
import Theorems.hex_24.hex_5e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k0797
import Theorems.hex_c9.hex_5b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k0798
import Theorems.hex_28.hex_f9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k0799
import Theorems.hex_bd.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k0800

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_s32` (blocks [52775500, 52776000)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52775500 <= b) (hhi : b < 52776000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52775760 with h12 | h12
  · rcases Nat.lt_or_ge b 52775640 with h6 | h6
    · rcases Nat.lt_or_ge b 52775580 with h3 | h3
      · rcases Nat.lt_or_ge b 52775540 with h1 | h1
        · rcases Nat.lt_or_ge b 52775520 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k0776 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k0777 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52775560 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k0778 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k0779 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52775620 with h5 | h5
        · rcases Nat.lt_or_ge b 52775600 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k0780 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k0781 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k0782 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52775700 with h9 | h9
      · rcases Nat.lt_or_ge b 52775680 with h8 | h8
        · rcases Nat.lt_or_ge b 52775660 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k0783 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k0784 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k0785 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52775740 with h11 | h11
        · rcases Nat.lt_or_ge b 52775720 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k0786 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k0787 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k0788 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52775880 with h18 | h18
    · rcases Nat.lt_or_ge b 52775820 with h15 | h15
      · rcases Nat.lt_or_ge b 52775800 with h14 | h14
        · rcases Nat.lt_or_ge b 52775780 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k0789 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k0790 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k0791 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52775860 with h17 | h17
        · rcases Nat.lt_or_ge b 52775840 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k0792 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k0793 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k0794 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52775940 with h21 | h21
      · rcases Nat.lt_or_ge b 52775920 with h20 | h20
        · rcases Nat.lt_or_ge b 52775900 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k0795 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k0796 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k0797 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52775980 with h23 | h23
        · rcases Nat.lt_or_ge b 52775960 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k0798 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k0799 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k0800 b hb (by omega) (by omega)
