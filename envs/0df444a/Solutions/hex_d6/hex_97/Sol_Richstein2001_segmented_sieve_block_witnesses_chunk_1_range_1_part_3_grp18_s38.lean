-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_s38
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-17T07:19:01.540235+00:00
-- url     : https://prove2.me/submissions/78d55927-227a-4412-bb12-713786871111

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_99.hex_52.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0926
import Theorems.hex_99.hex_43.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0927
import Theorems.hex_88.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0928
import Theorems.hex_be.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0929
import Theorems.hex_84.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0930
import Theorems.hex_68.hex_58.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0931
import Theorems.hex_4a.hex_5e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0932
import Theorems.hex_bc.hex_a6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0933
import Theorems.hex_e0.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0934
import Theorems.hex_a5.hex_e0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0935
import Theorems.hex_3b.hex_fa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0936
import Theorems.hex_90.hex_fb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0937
import Theorems.hex_85.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0938
import Theorems.hex_95.hex_ae.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0939
import Theorems.hex_7e.hex_17.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0940
import Theorems.hex_4a.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0941
import Theorems.hex_05.hex_26.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0942
import Theorems.hex_4a.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0943
import Theorems.hex_94.hex_b3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0944
import Theorems.hex_f2.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0945
import Theorems.hex_81.hex_bb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0946
import Theorems.hex_6f.hex_63.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0947
import Theorems.hex_f3.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0948
import Theorems.hex_2b.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0949
import Theorems.hex_9b.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0950

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_s38` (blocks [52698500, 52699000)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52698500 <= b) (hhi : b < 52699000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52698760 with h12 | h12
  · rcases Nat.lt_or_ge b 52698640 with h6 | h6
    · rcases Nat.lt_or_ge b 52698580 with h3 | h3
      · rcases Nat.lt_or_ge b 52698540 with h1 | h1
        · rcases Nat.lt_or_ge b 52698520 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0926 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0927 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52698560 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0928 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0929 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52698620 with h5 | h5
        · rcases Nat.lt_or_ge b 52698600 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0930 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0931 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0932 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52698700 with h9 | h9
      · rcases Nat.lt_or_ge b 52698680 with h8 | h8
        · rcases Nat.lt_or_ge b 52698660 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0933 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0934 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0935 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52698740 with h11 | h11
        · rcases Nat.lt_or_ge b 52698720 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0936 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0937 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0938 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52698880 with h18 | h18
    · rcases Nat.lt_or_ge b 52698820 with h15 | h15
      · rcases Nat.lt_or_ge b 52698800 with h14 | h14
        · rcases Nat.lt_or_ge b 52698780 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0939 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0940 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0941 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52698860 with h17 | h17
        · rcases Nat.lt_or_ge b 52698840 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0942 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0943 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0944 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52698940 with h21 | h21
      · rcases Nat.lt_or_ge b 52698920 with h20 | h20
        · rcases Nat.lt_or_ge b 52698900 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0945 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0946 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0947 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52698980 with h23 | h23
        · rcases Nat.lt_or_ge b 52698960 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0948 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0949 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0950 b hb (by omega) (by omega)
