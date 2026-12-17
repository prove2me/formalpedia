-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_s29
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-17T07:40:59.237088+00:00
-- url     : https://prove2.me/submissions/3e19afa2-2905-4801-a42f-3f187ddec1e6

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_dc.hex_fb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0701
import Theorems.hex_51.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0702
import Theorems.hex_89.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0703
import Theorems.hex_68.hex_df.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0704
import Theorems.hex_6a.hex_a7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0705
import Theorems.hex_80.hex_29.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0706
import Theorems.hex_d5.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0707
import Theorems.hex_5f.hex_3b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0708
import Theorems.hex_6e.hex_94.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0709
import Theorems.hex_95.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0710
import Theorems.hex_20.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0711
import Theorems.hex_b8.hex_0a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0712
import Theorems.hex_07.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0713
import Theorems.hex_0f.hex_7b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0714
import Theorems.hex_89.hex_99.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0715
import Theorems.hex_df.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0716
import Theorems.hex_3f.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0717
import Theorems.hex_96.hex_47.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0718
import Theorems.hex_3e.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0719
import Theorems.hex_a5.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0720
import Theorems.hex_54.hex_0b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0721
import Theorems.hex_1f.hex_ca.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0722
import Theorems.hex_6f.hex_a4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0723
import Theorems.hex_82.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0724
import Theorems.hex_55.hex_b2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0725

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_s29` (blocks [52694000, 52694500)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52694000 <= b) (hhi : b < 52694500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52694260 with h12 | h12
  · rcases Nat.lt_or_ge b 52694140 with h6 | h6
    · rcases Nat.lt_or_ge b 52694080 with h3 | h3
      · rcases Nat.lt_or_ge b 52694040 with h1 | h1
        · rcases Nat.lt_or_ge b 52694020 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0701 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0702 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52694060 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0703 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0704 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52694120 with h5 | h5
        · rcases Nat.lt_or_ge b 52694100 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0705 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0706 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0707 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52694200 with h9 | h9
      · rcases Nat.lt_or_ge b 52694180 with h8 | h8
        · rcases Nat.lt_or_ge b 52694160 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0708 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0709 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0710 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52694240 with h11 | h11
        · rcases Nat.lt_or_ge b 52694220 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0711 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0712 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0713 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52694380 with h18 | h18
    · rcases Nat.lt_or_ge b 52694320 with h15 | h15
      · rcases Nat.lt_or_ge b 52694300 with h14 | h14
        · rcases Nat.lt_or_ge b 52694280 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0714 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0715 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0716 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52694360 with h17 | h17
        · rcases Nat.lt_or_ge b 52694340 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0717 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0718 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0719 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52694440 with h21 | h21
      · rcases Nat.lt_or_ge b 52694420 with h20 | h20
        · rcases Nat.lt_or_ge b 52694400 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0720 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0721 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0722 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52694480 with h23 | h23
        · rcases Nat.lt_or_ge b 52694460 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0723 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0724 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0725 b hb (by omega) (by omega)
