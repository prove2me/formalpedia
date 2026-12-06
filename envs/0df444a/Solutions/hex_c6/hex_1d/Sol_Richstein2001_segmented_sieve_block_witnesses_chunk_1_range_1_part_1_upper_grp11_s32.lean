-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_s32
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-05T23:22:40.264324+00:00
-- url     : https://prove2.me/submissions/ba8e7c91-74cd-4efd-8354-221ea7669962
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_a1.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1551
import Theorems.hex_76.hex_fa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1552
import Theorems.hex_cc.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1553
import Theorems.hex_f5.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1554
import Theorems.hex_f0.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1555
import Theorems.hex_c2.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1556
import Theorems.hex_3d.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1557
import Theorems.hex_42.hex_b3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1558
import Theorems.hex_94.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1559
import Theorems.hex_6a.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1560
import Theorems.hex_82.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1561
import Theorems.hex_4a.hex_a7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1562
import Theorems.hex_84.hex_c3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1563
import Theorems.hex_25.hex_df.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1564
import Theorems.hex_ae.hex_ae.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1565
import Theorems.hex_38.hex_f9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1566
import Theorems.hex_a3.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1567
import Theorems.hex_cc.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1568
import Theorems.hex_10.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1569
import Theorems.hex_42.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1570
import Theorems.hex_4c.hex_d1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1571
import Theorems.hex_41.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1572
import Theorems.hex_87.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1573
import Theorems.hex_67.hex_42.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1574
import Theorems.hex_0c.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1575
import Theorems.hex_62.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1576
import Theorems.hex_3a.hex_c5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1577
import Theorems.hex_86.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1578
import Theorems.hex_20.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1579
import Theorems.hex_35.hex_62.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1580
import Theorems.hex_e9.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1581
import Theorems.hex_47.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1582
import Theorems.hex_23.hex_3e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1583
import Theorems.hex_3d.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1584
import Theorems.hex_82.hex_57.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1585
import Theorems.hex_34.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1586
import Theorems.hex_eb.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1587
import Theorems.hex_9a.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1588
import Theorems.hex_6d.hex_e1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1589
import Theorems.hex_f8.hex_63.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1590
import Theorems.hex_6c.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1591
import Theorems.hex_7d.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1592
import Theorems.hex_8b.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1593
import Theorems.hex_01.hex_21.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1594
import Theorems.hex_ba.hex_ca.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1595
import Theorems.hex_98.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1596
import Theorems.hex_dc.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1597
import Theorems.hex_10.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1598
import Theorems.hex_1f.hex_09.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1599
import Theorems.hex_f6.hex_65.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1600

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_s32` (blocks [50520500, 50521000)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50520500 <= b) (hhi : b < 50521000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 50520750 with h24 | h24
  · rcases Nat.lt_or_ge b 50520630 with h12 | h12
    · rcases Nat.lt_or_ge b 50520570 with h6 | h6
      · rcases Nat.lt_or_ge b 50520540 with h3 | h3
        · rcases Nat.lt_or_ge b 50520520 with h1 | h1
          · rcases Nat.lt_or_ge b 50520510 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1551 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1552 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 50520530 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1553 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1554 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50520560 with h5 | h5
          · rcases Nat.lt_or_ge b 50520550 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1555 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1556 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1557 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50520600 with h9 | h9
        · rcases Nat.lt_or_ge b 50520590 with h8 | h8
          · rcases Nat.lt_or_ge b 50520580 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1558 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1559 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1560 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50520620 with h11 | h11
          · rcases Nat.lt_or_ge b 50520610 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1561 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1562 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1563 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50520690 with h18 | h18
      · rcases Nat.lt_or_ge b 50520660 with h15 | h15
        · rcases Nat.lt_or_ge b 50520650 with h14 | h14
          · rcases Nat.lt_or_ge b 50520640 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1564 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1565 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1566 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50520680 with h17 | h17
          · rcases Nat.lt_or_ge b 50520670 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1567 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1568 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1569 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50520720 with h21 | h21
        · rcases Nat.lt_or_ge b 50520710 with h20 | h20
          · rcases Nat.lt_or_ge b 50520700 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1570 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1571 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1572 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50520740 with h23 | h23
          · rcases Nat.lt_or_ge b 50520730 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1573 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1574 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1575 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 50520880 with h37 | h37
    · rcases Nat.lt_or_ge b 50520820 with h31 | h31
      · rcases Nat.lt_or_ge b 50520790 with h28 | h28
        · rcases Nat.lt_or_ge b 50520770 with h26 | h26
          · rcases Nat.lt_or_ge b 50520760 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1576 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1577 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 50520780 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1578 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1579 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50520810 with h30 | h30
          · rcases Nat.lt_or_ge b 50520800 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1580 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1581 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1582 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50520850 with h34 | h34
        · rcases Nat.lt_or_ge b 50520840 with h33 | h33
          · rcases Nat.lt_or_ge b 50520830 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1583 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1584 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1585 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50520870 with h36 | h36
          · rcases Nat.lt_or_ge b 50520860 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1586 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1587 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1588 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50520940 with h43 | h43
      · rcases Nat.lt_or_ge b 50520910 with h40 | h40
        · rcases Nat.lt_or_ge b 50520900 with h39 | h39
          · rcases Nat.lt_or_ge b 50520890 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1589 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1590 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1591 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50520930 with h42 | h42
          · rcases Nat.lt_or_ge b 50520920 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1592 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1593 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1594 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50520970 with h46 | h46
        · rcases Nat.lt_or_ge b 50520960 with h45 | h45
          · rcases Nat.lt_or_ge b 50520950 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1595 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1596 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1597 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50520990 with h48 | h48
          · rcases Nat.lt_or_ge b 50520980 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1598 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1599 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k1600 b hb (by omega) (by omega)
