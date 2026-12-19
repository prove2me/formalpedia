-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s62
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-18T05:52:12.042662+00:00
-- url     : https://prove2.me/submissions/c036ff44-7138-480e-b16e-edf1da9004ed

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_06.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1526
import Theorems.hex_db.hex_92.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1527
import Theorems.hex_35.hex_e5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1528
import Theorems.hex_74.hex_18.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1529
import Theorems.hex_f6.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1530
import Theorems.hex_4b.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1531
import Theorems.hex_c9.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1532
import Theorems.hex_74.hex_7e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1533
import Theorems.hex_b8.hex_2c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1534
import Theorems.hex_5a.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1535
import Theorems.hex_07.hex_1b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1536
import Theorems.hex_6f.hex_cd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1537
import Theorems.hex_8d.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1538
import Theorems.hex_65.hex_41.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1539
import Theorems.hex_c3.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1540
import Theorems.hex_f1.hex_65.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1541
import Theorems.hex_d5.hex_60.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1542
import Theorems.hex_76.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1543
import Theorems.hex_70.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1544
import Theorems.hex_21.hex_54.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1545
import Theorems.hex_a2.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1546
import Theorems.hex_ca.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1547
import Theorems.hex_5e.hex_95.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1548
import Theorems.hex_d2.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1549
import Theorems.hex_97.hex_9d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1550

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s62` (blocks [52310500, 52311000)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52310500 <= b) (hhi : b < 52311000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52310760 with h12 | h12
  · rcases Nat.lt_or_ge b 52310640 with h6 | h6
    · rcases Nat.lt_or_ge b 52310580 with h3 | h3
      · rcases Nat.lt_or_ge b 52310540 with h1 | h1
        · rcases Nat.lt_or_ge b 52310520 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1526 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1527 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52310560 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1528 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1529 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52310620 with h5 | h5
        · rcases Nat.lt_or_ge b 52310600 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1530 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1531 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1532 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52310700 with h9 | h9
      · rcases Nat.lt_or_ge b 52310680 with h8 | h8
        · rcases Nat.lt_or_ge b 52310660 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1533 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1534 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1535 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52310740 with h11 | h11
        · rcases Nat.lt_or_ge b 52310720 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1536 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1537 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1538 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52310880 with h18 | h18
    · rcases Nat.lt_or_ge b 52310820 with h15 | h15
      · rcases Nat.lt_or_ge b 52310800 with h14 | h14
        · rcases Nat.lt_or_ge b 52310780 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1539 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1540 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1541 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52310860 with h17 | h17
        · rcases Nat.lt_or_ge b 52310840 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1542 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1543 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1544 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52310940 with h21 | h21
      · rcases Nat.lt_or_ge b 52310920 with h20 | h20
        · rcases Nat.lt_or_ge b 52310900 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1545 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1546 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1547 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52310980 with h23 | h23
        · rcases Nat.lt_or_ge b 52310960 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1548 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1549 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1550 b hb (by omega) (by omega)
