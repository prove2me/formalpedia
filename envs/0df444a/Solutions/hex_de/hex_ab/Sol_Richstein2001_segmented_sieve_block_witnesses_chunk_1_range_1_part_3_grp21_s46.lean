-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_s46
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-16T19:42:23.411655+00:00
-- url     : https://prove2.me/submissions/7af33cf4-c7db-4817-9145-0315816b871e

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_4c.hex_bb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k1126
import Theorems.hex_f8.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k1127
import Theorems.hex_71.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k1128
import Theorems.hex_b4.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k1129
import Theorems.hex_da.hex_c0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k1130
import Theorems.hex_aa.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k1131
import Theorems.hex_a8.hex_8e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k1132
import Theorems.hex_b0.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k1133
import Theorems.hex_46.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k1134
import Theorems.hex_a3.hex_0e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k1135
import Theorems.hex_e9.hex_50.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k1136
import Theorems.hex_9a.hex_fb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k1137
import Theorems.hex_b8.hex_e0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k1138
import Theorems.hex_aa.hex_ad.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k1139
import Theorems.hex_16.hex_67.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k1140
import Theorems.hex_64.hex_14.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k1141
import Theorems.hex_a0.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k1142
import Theorems.hex_13.hex_67.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k1143
import Theorems.hex_14.hex_5b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k1144
import Theorems.hex_33.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k1145
import Theorems.hex_50.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k1146
import Theorems.hex_63.hex_99.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k1147
import Theorems.hex_52.hex_27.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k1148
import Theorems.hex_52.hex_f1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k1149
import Theorems.hex_dd.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k1150

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_s46` (blocks [52822500, 52823000)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52822500 <= b) (hhi : b < 52823000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52822760 with h12 | h12
  · rcases Nat.lt_or_ge b 52822640 with h6 | h6
    · rcases Nat.lt_or_ge b 52822580 with h3 | h3
      · rcases Nat.lt_or_ge b 52822540 with h1 | h1
        · rcases Nat.lt_or_ge b 52822520 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k1126 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k1127 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52822560 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k1128 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k1129 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52822620 with h5 | h5
        · rcases Nat.lt_or_ge b 52822600 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k1130 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k1131 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k1132 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52822700 with h9 | h9
      · rcases Nat.lt_or_ge b 52822680 with h8 | h8
        · rcases Nat.lt_or_ge b 52822660 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k1133 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k1134 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k1135 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52822740 with h11 | h11
        · rcases Nat.lt_or_ge b 52822720 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k1136 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k1137 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k1138 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52822880 with h18 | h18
    · rcases Nat.lt_or_ge b 52822820 with h15 | h15
      · rcases Nat.lt_or_ge b 52822800 with h14 | h14
        · rcases Nat.lt_or_ge b 52822780 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k1139 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k1140 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k1141 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52822860 with h17 | h17
        · rcases Nat.lt_or_ge b 52822840 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k1142 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k1143 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k1144 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52822940 with h21 | h21
      · rcases Nat.lt_or_ge b 52822920 with h20 | h20
        · rcases Nat.lt_or_ge b 52822900 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k1145 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k1146 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k1147 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52822980 with h23 | h23
        · rcases Nat.lt_or_ge b 52822960 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k1148 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k1149 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k1150 b hb (by omega) (by omega)
