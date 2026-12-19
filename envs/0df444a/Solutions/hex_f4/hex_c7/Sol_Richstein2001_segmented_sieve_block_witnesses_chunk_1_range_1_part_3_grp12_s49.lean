-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_s49
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-18T16:37:46.737022+00:00
-- url     : https://prove2.me/submissions/2e4fdd23-ec99-4957-8bf0-2a4c5cc823b5

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_a2.hex_c3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k1201
import Theorems.hex_d3.hex_07.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k1202
import Theorems.hex_d8.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k1203
import Theorems.hex_83.hex_5e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k1204
import Theorems.hex_45.hex_47.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k1205
import Theorems.hex_a5.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k1206
import Theorems.hex_e2.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k1207
import Theorems.hex_08.hex_57.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k1208
import Theorems.hex_3a.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k1209
import Theorems.hex_2a.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k1210
import Theorems.hex_d2.hex_5e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k1211
import Theorems.hex_3a.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k1212
import Theorems.hex_2c.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k1213
import Theorems.hex_ac.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k1214
import Theorems.hex_c4.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k1215
import Theorems.hex_b4.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k1216
import Theorems.hex_15.hex_4c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k1217
import Theorems.hex_c5.hex_27.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k1218
import Theorems.hex_25.hex_ee.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k1219
import Theorems.hex_d1.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k1220
import Theorems.hex_d6.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k1221
import Theorems.hex_98.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k1222
import Theorems.hex_93.hex_5e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k1223
import Theorems.hex_e7.hex_2c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k1224
import Theorems.hex_85.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k1225

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_s49` (blocks [52464000, 52464500)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52464000 <= b) (hhi : b < 52464500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52464260 with h12 | h12
  · rcases Nat.lt_or_ge b 52464140 with h6 | h6
    · rcases Nat.lt_or_ge b 52464080 with h3 | h3
      · rcases Nat.lt_or_ge b 52464040 with h1 | h1
        · rcases Nat.lt_or_ge b 52464020 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k1201 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k1202 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52464060 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k1203 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k1204 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52464120 with h5 | h5
        · rcases Nat.lt_or_ge b 52464100 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k1205 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k1206 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k1207 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52464200 with h9 | h9
      · rcases Nat.lt_or_ge b 52464180 with h8 | h8
        · rcases Nat.lt_or_ge b 52464160 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k1208 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k1209 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k1210 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52464240 with h11 | h11
        · rcases Nat.lt_or_ge b 52464220 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k1211 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k1212 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k1213 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52464380 with h18 | h18
    · rcases Nat.lt_or_ge b 52464320 with h15 | h15
      · rcases Nat.lt_or_ge b 52464300 with h14 | h14
        · rcases Nat.lt_or_ge b 52464280 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k1214 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k1215 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k1216 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52464360 with h17 | h17
        · rcases Nat.lt_or_ge b 52464340 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k1217 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k1218 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k1219 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52464440 with h21 | h21
      · rcases Nat.lt_or_ge b 52464420 with h20 | h20
        · rcases Nat.lt_or_ge b 52464400 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k1220 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k1221 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k1222 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52464480 with h23 | h23
        · rcases Nat.lt_or_ge b 52464460 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k1223 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k1224 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k1225 b hb (by omega) (by omega)
