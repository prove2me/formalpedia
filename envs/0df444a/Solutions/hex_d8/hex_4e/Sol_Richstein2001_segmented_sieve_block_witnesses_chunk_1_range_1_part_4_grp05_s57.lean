-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_s57
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-19T08:47:27.716683+00:00
-- url     : https://prove2.me/submissions/8c898d7c-080c-40ad-a2d3-90cf2db2e67e

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_a3.hex_08.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1401
import Theorems.hex_99.hex_78.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1402
import Theorems.hex_12.hex_c2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1403
import Theorems.hex_77.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1404
import Theorems.hex_04.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1405
import Theorems.hex_b8.hex_54.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1406
import Theorems.hex_0d.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1407
import Theorems.hex_a4.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1408
import Theorems.hex_09.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1409
import Theorems.hex_48.hex_39.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1410
import Theorems.hex_97.hex_41.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1411
import Theorems.hex_e8.hex_69.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1412
import Theorems.hex_39.hex_8e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1413
import Theorems.hex_b4.hex_26.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1414
import Theorems.hex_f7.hex_29.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1415
import Theorems.hex_4e.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1416
import Theorems.hex_c1.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1417
import Theorems.hex_a5.hex_98.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1418
import Theorems.hex_25.hex_2c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1419
import Theorems.hex_98.hex_02.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1420
import Theorems.hex_21.hex_2e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1421
import Theorems.hex_89.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1422
import Theorems.hex_2c.hex_5f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1423
import Theorems.hex_d7.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1424
import Theorems.hex_a0.hex_41.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1425

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_s57` (blocks [53188000, 53188500)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 53188000 <= b) (hhi : b < 53188500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 53188260 with h12 | h12
  · rcases Nat.lt_or_ge b 53188140 with h6 | h6
    · rcases Nat.lt_or_ge b 53188080 with h3 | h3
      · rcases Nat.lt_or_ge b 53188040 with h1 | h1
        · rcases Nat.lt_or_ge b 53188020 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1401 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1402 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 53188060 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1403 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1404 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53188120 with h5 | h5
        · rcases Nat.lt_or_ge b 53188100 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1405 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1406 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1407 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 53188200 with h9 | h9
      · rcases Nat.lt_or_ge b 53188180 with h8 | h8
        · rcases Nat.lt_or_ge b 53188160 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1408 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1409 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1410 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53188240 with h11 | h11
        · rcases Nat.lt_or_ge b 53188220 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1411 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1412 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1413 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 53188380 with h18 | h18
    · rcases Nat.lt_or_ge b 53188320 with h15 | h15
      · rcases Nat.lt_or_ge b 53188300 with h14 | h14
        · rcases Nat.lt_or_ge b 53188280 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1414 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1415 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1416 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53188360 with h17 | h17
        · rcases Nat.lt_or_ge b 53188340 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1417 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1418 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1419 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 53188440 with h21 | h21
      · rcases Nat.lt_or_ge b 53188420 with h20 | h20
        · rcases Nat.lt_or_ge b 53188400 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1420 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1421 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1422 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53188480 with h23 | h23
        · rcases Nat.lt_or_ge b 53188460 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1423 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1424 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1425 b hb (by omega) (by omega)
