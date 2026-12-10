-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_s33
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-10T03:59:22.156981+00:00
-- url     : https://prove2.me/submissions/6f508ce0-e8e1-4e5e-a2df-73675ab50eec

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_cc.hex_56.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1601
import Theorems.hex_be.hex_e3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1602
import Theorems.hex_0e.hex_38.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1603
import Theorems.hex_cb.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1604
import Theorems.hex_3d.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1605
import Theorems.hex_c0.hex_62.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1606
import Theorems.hex_16.hex_62.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1607
import Theorems.hex_81.hex_e5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1608
import Theorems.hex_3b.hex_c5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1609
import Theorems.hex_88.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1610
import Theorems.hex_37.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1611
import Theorems.hex_48.hex_04.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1612
import Theorems.hex_56.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1613
import Theorems.hex_21.hex_99.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1614
import Theorems.hex_f7.hex_cd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1615
import Theorems.hex_fe.hex_b2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1616
import Theorems.hex_49.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1617
import Theorems.hex_9c.hex_d0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1618
import Theorems.hex_6f.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1619
import Theorems.hex_bc.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1620
import Theorems.hex_bd.hex_17.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1621
import Theorems.hex_48.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1622
import Theorems.hex_0f.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1623
import Theorems.hex_89.hex_3e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1624
import Theorems.hex_8f.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1625
import Theorems.hex_34.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1626
import Theorems.hex_9d.hex_e9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1627
import Theorems.hex_a2.hex_07.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1628
import Theorems.hex_b7.hex_62.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1629
import Theorems.hex_f3.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1630
import Theorems.hex_f6.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1631
import Theorems.hex_b1.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1632
import Theorems.hex_84.hex_e1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1633
import Theorems.hex_47.hex_5f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1634
import Theorems.hex_2b.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1635
import Theorems.hex_78.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1636
import Theorems.hex_55.hex_c6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1637
import Theorems.hex_7a.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1638
import Theorems.hex_47.hex_f8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1639
import Theorems.hex_37.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1640
import Theorems.hex_fd.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1641
import Theorems.hex_50.hex_88.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1642
import Theorems.hex_44.hex_e9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1643
import Theorems.hex_05.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1644
import Theorems.hex_a1.hex_c5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1645
import Theorems.hex_9b.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1646
import Theorems.hex_8b.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1647
import Theorems.hex_be.hex_90.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1648
import Theorems.hex_a0.hex_17.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1649
import Theorems.hex_82.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1650

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_s33` (blocks [51096000, 51096500)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51096000 <= b) (hhi : b < 51096500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 51096250 with h24 | h24
  · rcases Nat.lt_or_ge b 51096130 with h12 | h12
    · rcases Nat.lt_or_ge b 51096070 with h6 | h6
      · rcases Nat.lt_or_ge b 51096040 with h3 | h3
        · rcases Nat.lt_or_ge b 51096020 with h1 | h1
          · rcases Nat.lt_or_ge b 51096010 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1601 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1602 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51096030 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1603 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1604 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51096060 with h5 | h5
          · rcases Nat.lt_or_ge b 51096050 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1605 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1606 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1607 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51096100 with h9 | h9
        · rcases Nat.lt_or_ge b 51096090 with h8 | h8
          · rcases Nat.lt_or_ge b 51096080 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1608 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1609 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1610 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51096120 with h11 | h11
          · rcases Nat.lt_or_ge b 51096110 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1611 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1612 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1613 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51096190 with h18 | h18
      · rcases Nat.lt_or_ge b 51096160 with h15 | h15
        · rcases Nat.lt_or_ge b 51096150 with h14 | h14
          · rcases Nat.lt_or_ge b 51096140 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1614 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1615 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1616 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51096180 with h17 | h17
          · rcases Nat.lt_or_ge b 51096170 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1617 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1618 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1619 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51096220 with h21 | h21
        · rcases Nat.lt_or_ge b 51096210 with h20 | h20
          · rcases Nat.lt_or_ge b 51096200 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1620 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1621 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1622 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51096240 with h23 | h23
          · rcases Nat.lt_or_ge b 51096230 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1623 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1624 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1625 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 51096380 with h37 | h37
    · rcases Nat.lt_or_ge b 51096320 with h31 | h31
      · rcases Nat.lt_or_ge b 51096290 with h28 | h28
        · rcases Nat.lt_or_ge b 51096270 with h26 | h26
          · rcases Nat.lt_or_ge b 51096260 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1626 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1627 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51096280 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1628 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1629 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51096310 with h30 | h30
          · rcases Nat.lt_or_ge b 51096300 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1630 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1631 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1632 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51096350 with h34 | h34
        · rcases Nat.lt_or_ge b 51096340 with h33 | h33
          · rcases Nat.lt_or_ge b 51096330 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1633 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1634 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1635 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51096370 with h36 | h36
          · rcases Nat.lt_or_ge b 51096360 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1636 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1637 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1638 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51096440 with h43 | h43
      · rcases Nat.lt_or_ge b 51096410 with h40 | h40
        · rcases Nat.lt_or_ge b 51096400 with h39 | h39
          · rcases Nat.lt_or_ge b 51096390 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1639 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1640 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1641 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51096430 with h42 | h42
          · rcases Nat.lt_or_ge b 51096420 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1642 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1643 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1644 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51096470 with h46 | h46
        · rcases Nat.lt_or_ge b 51096460 with h45 | h45
          · rcases Nat.lt_or_ge b 51096450 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1645 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1646 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1647 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51096490 with h48 | h48
          · rcases Nat.lt_or_ge b 51096480 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1648 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1649 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k1650 b hb (by omega) (by omega)
