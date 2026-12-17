-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s56
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-17T17:34:49.8866+00:00
-- url     : https://prove2.me/submissions/e7998099-ce41-4853-9528-b284b23c550c

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_ca.hex_9c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1376
import Theorems.hex_45.hex_c6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1377
import Theorems.hex_52.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1378
import Theorems.hex_1c.hex_5a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1379
import Theorems.hex_28.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1380
import Theorems.hex_3c.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1381
import Theorems.hex_6f.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1382
import Theorems.hex_cc.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1383
import Theorems.hex_b1.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1384
import Theorems.hex_e5.hex_11.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1385
import Theorems.hex_c9.hex_bb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1386
import Theorems.hex_4e.hex_5d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1387
import Theorems.hex_d5.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1388
import Theorems.hex_79.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1389
import Theorems.hex_52.hex_ec.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1390
import Theorems.hex_a7.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1391
import Theorems.hex_e4.hex_76.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1392
import Theorems.hex_14.hex_9c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1393
import Theorems.hex_6f.hex_4d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1394
import Theorems.hex_fc.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1395
import Theorems.hex_30.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1396
import Theorems.hex_16.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1397
import Theorems.hex_11.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1398
import Theorems.hex_0e.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1399
import Theorems.hex_56.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1400

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s56` (blocks [52747500, 52748000)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52747500 <= b) (hhi : b < 52748000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52747760 with h12 | h12
  · rcases Nat.lt_or_ge b 52747640 with h6 | h6
    · rcases Nat.lt_or_ge b 52747580 with h3 | h3
      · rcases Nat.lt_or_ge b 52747540 with h1 | h1
        · rcases Nat.lt_or_ge b 52747520 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1376 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1377 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52747560 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1378 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1379 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52747620 with h5 | h5
        · rcases Nat.lt_or_ge b 52747600 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1380 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1381 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1382 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52747700 with h9 | h9
      · rcases Nat.lt_or_ge b 52747680 with h8 | h8
        · rcases Nat.lt_or_ge b 52747660 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1383 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1384 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1385 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52747740 with h11 | h11
        · rcases Nat.lt_or_ge b 52747720 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1386 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1387 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1388 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52747880 with h18 | h18
    · rcases Nat.lt_or_ge b 52747820 with h15 | h15
      · rcases Nat.lt_or_ge b 52747800 with h14 | h14
        · rcases Nat.lt_or_ge b 52747780 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1389 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1390 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1391 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52747860 with h17 | h17
        · rcases Nat.lt_or_ge b 52747840 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1392 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1393 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1394 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52747940 with h21 | h21
      · rcases Nat.lt_or_ge b 52747920 with h20 | h20
        · rcases Nat.lt_or_ge b 52747900 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1395 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1396 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1397 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52747980 with h23 | h23
        · rcases Nat.lt_or_ge b 52747960 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1398 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1399 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1400 b hb (by omega) (by omega)
