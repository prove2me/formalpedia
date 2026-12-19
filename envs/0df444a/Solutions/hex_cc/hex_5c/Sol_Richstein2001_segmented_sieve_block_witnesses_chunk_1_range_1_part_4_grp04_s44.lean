-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_s44
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-19T02:45:39.236715+00:00
-- url     : https://prove2.me/submissions/d48543c5-d57f-49d3-84de-c6cb1ad1040e

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_06.hex_a4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1076
import Theorems.hex_16.hex_8e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1077
import Theorems.hex_54.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1078
import Theorems.hex_41.hex_a3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1079
import Theorems.hex_b7.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1080
import Theorems.hex_5e.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1081
import Theorems.hex_a5.hex_05.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1082
import Theorems.hex_24.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1083
import Theorems.hex_ce.hex_23.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1084
import Theorems.hex_f9.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1085
import Theorems.hex_f6.hex_e6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1086
import Theorems.hex_cb.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1087
import Theorems.hex_6a.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1088
import Theorems.hex_85.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1089
import Theorems.hex_43.hex_58.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1090
import Theorems.hex_09.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1091
import Theorems.hex_24.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1092
import Theorems.hex_b0.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1093
import Theorems.hex_3d.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1094
import Theorems.hex_72.hex_9f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1095
import Theorems.hex_bb.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1096
import Theorems.hex_a1.hex_9d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1097
import Theorems.hex_57.hex_4c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1098
import Theorems.hex_46.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1099
import Theorems.hex_ad.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1100

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_s44` (blocks [53141500, 53142000)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 53141500 <= b) (hhi : b < 53142000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 53141760 with h12 | h12
  · rcases Nat.lt_or_ge b 53141640 with h6 | h6
    · rcases Nat.lt_or_ge b 53141580 with h3 | h3
      · rcases Nat.lt_or_ge b 53141540 with h1 | h1
        · rcases Nat.lt_or_ge b 53141520 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1076 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1077 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 53141560 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1078 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1079 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53141620 with h5 | h5
        · rcases Nat.lt_or_ge b 53141600 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1080 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1081 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1082 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 53141700 with h9 | h9
      · rcases Nat.lt_or_ge b 53141680 with h8 | h8
        · rcases Nat.lt_or_ge b 53141660 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1083 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1084 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1085 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53141740 with h11 | h11
        · rcases Nat.lt_or_ge b 53141720 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1086 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1087 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1088 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 53141880 with h18 | h18
    · rcases Nat.lt_or_ge b 53141820 with h15 | h15
      · rcases Nat.lt_or_ge b 53141800 with h14 | h14
        · rcases Nat.lt_or_ge b 53141780 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1089 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1090 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1091 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53141860 with h17 | h17
        · rcases Nat.lt_or_ge b 53141840 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1092 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1093 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1094 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 53141940 with h21 | h21
      · rcases Nat.lt_or_ge b 53141920 with h20 | h20
        · rcases Nat.lt_or_ge b 53141900 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1095 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1096 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1097 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53141980 with h23 | h23
        · rcases Nat.lt_or_ge b 53141960 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1098 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1099 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1100 b hb (by omega) (by omega)
