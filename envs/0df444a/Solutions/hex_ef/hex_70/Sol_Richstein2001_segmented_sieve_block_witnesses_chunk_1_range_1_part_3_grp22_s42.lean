-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_s42
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-16T13:41:14.265485+00:00
-- url     : https://prove2.me/submissions/c4aeb3df-8f99-434a-b566-8d56e19aedad

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_be.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k1026
import Theorems.hex_af.hex_c9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k1027
import Theorems.hex_42.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k1028
import Theorems.hex_d3.hex_eb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k1029
import Theorems.hex_e0.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k1030
import Theorems.hex_5c.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k1031
import Theorems.hex_47.hex_f4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k1032
import Theorems.hex_07.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k1033
import Theorems.hex_6e.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k1034
import Theorems.hex_20.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k1035
import Theorems.hex_16.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k1036
import Theorems.hex_cf.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k1037
import Theorems.hex_2f.hex_17.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k1038
import Theorems.hex_38.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k1039
import Theorems.hex_c9.hex_39.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k1040
import Theorems.hex_b5.hex_08.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k1041
import Theorems.hex_7e.hex_98.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k1042
import Theorems.hex_98.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k1043
import Theorems.hex_46.hex_23.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k1044
import Theorems.hex_6e.hex_90.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k1045
import Theorems.hex_a7.hex_04.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k1046
import Theorems.hex_ff.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k1047
import Theorems.hex_31.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k1048
import Theorems.hex_58.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k1049
import Theorems.hex_22.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k1050

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_s42` (blocks [52860500, 52861000)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52860500 <= b) (hhi : b < 52861000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52860760 with h12 | h12
  · rcases Nat.lt_or_ge b 52860640 with h6 | h6
    · rcases Nat.lt_or_ge b 52860580 with h3 | h3
      · rcases Nat.lt_or_ge b 52860540 with h1 | h1
        · rcases Nat.lt_or_ge b 52860520 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k1026 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k1027 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52860560 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k1028 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k1029 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52860620 with h5 | h5
        · rcases Nat.lt_or_ge b 52860600 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k1030 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k1031 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k1032 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52860700 with h9 | h9
      · rcases Nat.lt_or_ge b 52860680 with h8 | h8
        · rcases Nat.lt_or_ge b 52860660 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k1033 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k1034 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k1035 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52860740 with h11 | h11
        · rcases Nat.lt_or_ge b 52860720 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k1036 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k1037 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k1038 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52860880 with h18 | h18
    · rcases Nat.lt_or_ge b 52860820 with h15 | h15
      · rcases Nat.lt_or_ge b 52860800 with h14 | h14
        · rcases Nat.lt_or_ge b 52860780 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k1039 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k1040 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k1041 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52860860 with h17 | h17
        · rcases Nat.lt_or_ge b 52860840 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k1042 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k1043 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k1044 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52860940 with h21 | h21
      · rcases Nat.lt_or_ge b 52860920 with h20 | h20
        · rcases Nat.lt_or_ge b 52860900 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k1045 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k1046 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k1047 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52860980 with h23 | h23
        · rcases Nat.lt_or_ge b 52860960 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k1048 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k1049 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k1050 b hb (by omega) (by omega)
