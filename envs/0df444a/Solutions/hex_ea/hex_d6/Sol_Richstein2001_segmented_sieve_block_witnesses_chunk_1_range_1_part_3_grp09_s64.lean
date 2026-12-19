-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_s64
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-18T11:22:08.438951+00:00
-- url     : https://prove2.me/submissions/a426b44e-a068-4035-8987-d514b2e2f57e

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_c5.hex_2b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k1576
import Theorems.hex_41.hex_0a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k1577
import Theorems.hex_64.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k1578
import Theorems.hex_59.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k1579
import Theorems.hex_39.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k1580
import Theorems.hex_1b.hex_23.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k1581
import Theorems.hex_4a.hex_30.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k1582
import Theorems.hex_f6.hex_2e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k1583
import Theorems.hex_8c.hex_7c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k1584
import Theorems.hex_64.hex_da.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k1585
import Theorems.hex_fb.hex_ad.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k1586
import Theorems.hex_c7.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k1587
import Theorems.hex_3b.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k1588
import Theorems.hex_08.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k1589
import Theorems.hex_65.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k1590
import Theorems.hex_d8.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k1591
import Theorems.hex_70.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k1592
import Theorems.hex_13.hex_95.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k1593
import Theorems.hex_ea.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k1594
import Theorems.hex_90.hex_a7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k1595
import Theorems.hex_5f.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k1596
import Theorems.hex_da.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k1597
import Theorems.hex_cc.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k1598
import Theorems.hex_e4.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k1599
import Theorems.hex_d9.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k1600

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_s64` (blocks [52351500, 52352000)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52351500 <= b) (hhi : b < 52352000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52351760 with h12 | h12
  · rcases Nat.lt_or_ge b 52351640 with h6 | h6
    · rcases Nat.lt_or_ge b 52351580 with h3 | h3
      · rcases Nat.lt_or_ge b 52351540 with h1 | h1
        · rcases Nat.lt_or_ge b 52351520 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k1576 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k1577 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52351560 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k1578 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k1579 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52351620 with h5 | h5
        · rcases Nat.lt_or_ge b 52351600 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k1580 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k1581 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k1582 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52351700 with h9 | h9
      · rcases Nat.lt_or_ge b 52351680 with h8 | h8
        · rcases Nat.lt_or_ge b 52351660 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k1583 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k1584 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k1585 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52351740 with h11 | h11
        · rcases Nat.lt_or_ge b 52351720 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k1586 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k1587 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k1588 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52351880 with h18 | h18
    · rcases Nat.lt_or_ge b 52351820 with h15 | h15
      · rcases Nat.lt_or_ge b 52351800 with h14 | h14
        · rcases Nat.lt_or_ge b 52351780 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k1589 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k1590 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k1591 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52351860 with h17 | h17
        · rcases Nat.lt_or_ge b 52351840 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k1592 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k1593 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k1594 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52351940 with h21 | h21
      · rcases Nat.lt_or_ge b 52351920 with h20 | h20
        · rcases Nat.lt_or_ge b 52351900 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k1595 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k1596 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k1597 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52351980 with h23 | h23
        · rcases Nat.lt_or_ge b 52351960 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k1598 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k1599 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k1600 b hb (by omega) (by omega)
