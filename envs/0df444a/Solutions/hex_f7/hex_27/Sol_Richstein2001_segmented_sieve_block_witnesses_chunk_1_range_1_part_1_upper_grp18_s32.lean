-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_s32
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-02T08:02:58.669871+00:00
-- url     : https://prove2.me/submissions/a7577795-d03e-4c76-829e-94597c1e1093

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_11.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1551
import Theorems.hex_76.hex_ea.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1552
import Theorems.hex_50.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1553
import Theorems.hex_26.hex_3b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1554
import Theorems.hex_ae.hex_63.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1555
import Theorems.hex_23.hex_c7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1556
import Theorems.hex_61.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1557
import Theorems.hex_55.hex_80.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1558
import Theorems.hex_80.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1559
import Theorems.hex_8f.hex_27.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1560
import Theorems.hex_0d.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1561
import Theorems.hex_65.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1562
import Theorems.hex_d6.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1563
import Theorems.hex_6e.hex_07.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1564
import Theorems.hex_26.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1565
import Theorems.hex_95.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1566
import Theorems.hex_17.hex_56.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1567
import Theorems.hex_72.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1568
import Theorems.hex_47.hex_07.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1569
import Theorems.hex_e5.hex_b3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1570
import Theorems.hex_62.hex_11.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1571
import Theorems.hex_70.hex_54.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1572
import Theorems.hex_50.hex_6d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1573
import Theorems.hex_f6.hex_05.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1574
import Theorems.hex_6b.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1575
import Theorems.hex_e7.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1576
import Theorems.hex_f2.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1577
import Theorems.hex_39.hex_4c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1578
import Theorems.hex_47.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1579
import Theorems.hex_ed.hex_b3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1580
import Theorems.hex_56.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1581
import Theorems.hex_b1.hex_bd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1582
import Theorems.hex_05.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1583
import Theorems.hex_45.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1584
import Theorems.hex_d7.hex_62.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1585
import Theorems.hex_69.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1586
import Theorems.hex_5d.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1587
import Theorems.hex_72.hex_c6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1588
import Theorems.hex_56.hex_e7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1589
import Theorems.hex_ff.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1590
import Theorems.hex_8e.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1591
import Theorems.hex_01.hex_2b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1592
import Theorems.hex_49.hex_cd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1593
import Theorems.hex_c1.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1594
import Theorems.hex_5a.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1595
import Theorems.hex_88.hex_c0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1596
import Theorems.hex_f2.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1597
import Theorems.hex_21.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1598
import Theorems.hex_d4.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1599
import Theorems.hex_87.hex_09.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1600

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_s32` (blocks [50867000, 50867500)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50867000 <= b) (hhi : b < 50867500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 50867250 with h24 | h24
  · rcases Nat.lt_or_ge b 50867130 with h12 | h12
    · rcases Nat.lt_or_ge b 50867070 with h6 | h6
      · rcases Nat.lt_or_ge b 50867040 with h3 | h3
        · rcases Nat.lt_or_ge b 50867020 with h1 | h1
          · rcases Nat.lt_or_ge b 50867010 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1551 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1552 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 50867030 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1553 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1554 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50867060 with h5 | h5
          · rcases Nat.lt_or_ge b 50867050 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1555 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1556 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1557 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50867100 with h9 | h9
        · rcases Nat.lt_or_ge b 50867090 with h8 | h8
          · rcases Nat.lt_or_ge b 50867080 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1558 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1559 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1560 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50867120 with h11 | h11
          · rcases Nat.lt_or_ge b 50867110 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1561 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1562 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1563 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50867190 with h18 | h18
      · rcases Nat.lt_or_ge b 50867160 with h15 | h15
        · rcases Nat.lt_or_ge b 50867150 with h14 | h14
          · rcases Nat.lt_or_ge b 50867140 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1564 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1565 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1566 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50867180 with h17 | h17
          · rcases Nat.lt_or_ge b 50867170 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1567 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1568 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1569 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50867220 with h21 | h21
        · rcases Nat.lt_or_ge b 50867210 with h20 | h20
          · rcases Nat.lt_or_ge b 50867200 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1570 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1571 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1572 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50867240 with h23 | h23
          · rcases Nat.lt_or_ge b 50867230 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1573 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1574 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1575 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 50867380 with h37 | h37
    · rcases Nat.lt_or_ge b 50867320 with h31 | h31
      · rcases Nat.lt_or_ge b 50867290 with h28 | h28
        · rcases Nat.lt_or_ge b 50867270 with h26 | h26
          · rcases Nat.lt_or_ge b 50867260 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1576 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1577 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 50867280 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1578 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1579 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50867310 with h30 | h30
          · rcases Nat.lt_or_ge b 50867300 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1580 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1581 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1582 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50867350 with h34 | h34
        · rcases Nat.lt_or_ge b 50867340 with h33 | h33
          · rcases Nat.lt_or_ge b 50867330 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1583 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1584 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1585 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50867370 with h36 | h36
          · rcases Nat.lt_or_ge b 50867360 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1586 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1587 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1588 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50867440 with h43 | h43
      · rcases Nat.lt_or_ge b 50867410 with h40 | h40
        · rcases Nat.lt_or_ge b 50867400 with h39 | h39
          · rcases Nat.lt_or_ge b 50867390 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1589 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1590 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1591 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50867430 with h42 | h42
          · rcases Nat.lt_or_ge b 50867420 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1592 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1593 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1594 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50867470 with h46 | h46
        · rcases Nat.lt_or_ge b 50867460 with h45 | h45
          · rcases Nat.lt_or_ge b 50867450 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1595 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1596 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1597 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50867490 with h48 | h48
          · rcases Nat.lt_or_ge b 50867480 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1598 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1599 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1600 b hb (by omega) (by omega)
