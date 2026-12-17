-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_s56
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-17T02:08:59.571788+00:00
-- url     : https://prove2.me/submissions/dfcdc26e-7bcd-49b8-8d47-576b604f554a

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_00.hex_9d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1376
import Theorems.hex_98.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1377
import Theorems.hex_68.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1378
import Theorems.hex_cf.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1379
import Theorems.hex_3e.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1380
import Theorems.hex_cc.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1381
import Theorems.hex_03.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1382
import Theorems.hex_e8.hex_c5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1383
import Theorems.hex_40.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1384
import Theorems.hex_95.hex_c6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1385
import Theorems.hex_5a.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1386
import Theorems.hex_20.hex_4c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1387
import Theorems.hex_d9.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1388
import Theorems.hex_cb.hex_a3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1389
import Theorems.hex_87.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1390
import Theorems.hex_ae.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1391
import Theorems.hex_92.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1392
import Theorems.hex_95.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1393
import Theorems.hex_cc.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1394
import Theorems.hex_91.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1395
import Theorems.hex_28.hex_57.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1396
import Theorems.hex_0f.hex_39.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1397
import Theorems.hex_57.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1398
import Theorems.hex_1f.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1399
import Theorems.hex_99.hex_43.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1400

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_s56` (blocks [52067500, 52068000)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52067500 <= b) (hhi : b < 52068000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52067760 with h12 | h12
  · rcases Nat.lt_or_ge b 52067640 with h6 | h6
    · rcases Nat.lt_or_ge b 52067580 with h3 | h3
      · rcases Nat.lt_or_ge b 52067540 with h1 | h1
        · rcases Nat.lt_or_ge b 52067520 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1376 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1377 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52067560 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1378 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1379 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52067620 with h5 | h5
        · rcases Nat.lt_or_ge b 52067600 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1380 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1381 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1382 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52067700 with h9 | h9
      · rcases Nat.lt_or_ge b 52067680 with h8 | h8
        · rcases Nat.lt_or_ge b 52067660 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1383 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1384 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1385 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52067740 with h11 | h11
        · rcases Nat.lt_or_ge b 52067720 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1386 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1387 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1388 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52067880 with h18 | h18
    · rcases Nat.lt_or_ge b 52067820 with h15 | h15
      · rcases Nat.lt_or_ge b 52067800 with h14 | h14
        · rcases Nat.lt_or_ge b 52067780 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1389 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1390 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1391 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52067860 with h17 | h17
        · rcases Nat.lt_or_ge b 52067840 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1392 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1393 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1394 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52067940 with h21 | h21
      · rcases Nat.lt_or_ge b 52067920 with h20 | h20
        · rcases Nat.lt_or_ge b 52067900 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1395 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1396 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1397 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52067980 with h23 | h23
        · rcases Nat.lt_or_ge b 52067960 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1398 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1399 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k1400 b hb (by omega) (by omega)
