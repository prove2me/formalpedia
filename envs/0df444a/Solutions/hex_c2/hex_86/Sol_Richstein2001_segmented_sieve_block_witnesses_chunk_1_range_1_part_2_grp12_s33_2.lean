-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s33
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T16:23:25.462134+00:00
-- url     : https://prove2.me/submissions/7127f6e8-7e42-47e8-8780-cd6db3d0e89f

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_39.hex_d1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1601
import Theorems.hex_5b.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1602
import Theorems.hex_4c.hex_d6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1603
import Theorems.hex_55.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1604
import Theorems.hex_ee.hex_f4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1605
import Theorems.hex_69.hex_e5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1606
import Theorems.hex_8e.hex_7e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1607
import Theorems.hex_7d.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1608
import Theorems.hex_c7.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1609
import Theorems.hex_68.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1610
import Theorems.hex_5b.hex_54.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1611
import Theorems.hex_72.hex_d6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1612
import Theorems.hex_cb.hex_c2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1613
import Theorems.hex_9a.hex_f4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1614
import Theorems.hex_4f.hex_33.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1615
import Theorems.hex_9f.hex_57.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1616
import Theorems.hex_72.hex_e0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1617
import Theorems.hex_00.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1618
import Theorems.hex_cd.hex_fa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1619
import Theorems.hex_1b.hex_ff.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1620
import Theorems.hex_a2.hex_5d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1621
import Theorems.hex_68.hex_2b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1622
import Theorems.hex_02.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1623
import Theorems.hex_33.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1624
import Theorems.hex_b7.hex_f6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1625
import Theorems.hex_47.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1626
import Theorems.hex_72.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1627
import Theorems.hex_2b.hex_66.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1628
import Theorems.hex_8d.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1629
import Theorems.hex_33.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1630
import Theorems.hex_ef.hex_41.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1631
import Theorems.hex_cb.hex_c9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1632
import Theorems.hex_06.hex_fb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1633
import Theorems.hex_71.hex_cd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1634
import Theorems.hex_0a.hex_ea.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1635
import Theorems.hex_cc.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1636
import Theorems.hex_95.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1637
import Theorems.hex_51.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1638
import Theorems.hex_5d.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1639
import Theorems.hex_a2.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1640
import Theorems.hex_9a.hex_df.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1641
import Theorems.hex_e2.hex_1b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1642
import Theorems.hex_3d.hex_eb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1643
import Theorems.hex_2d.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1644
import Theorems.hex_52.hex_62.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1645
import Theorems.hex_d8.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1646
import Theorems.hex_81.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1647
import Theorems.hex_0c.hex_54.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1648
import Theorems.hex_b1.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1649
import Theorems.hex_41.hex_9f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1650

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51456000 <= b) (hhi : b < 51456500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51456250 : b < 51456250 then
    if h_51456120 : b < 51456120 then
      if h_51456060 : b < 51456060 then
        if h_51456030 : b < 51456030 then
          if h_51456010 : b < 51456010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1601 b hb (by omega) (by omega)
          else
            if h_51456020 : b < 51456020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1602 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1603 b hb (by omega) (by omega)
        else
          if h_51456040 : b < 51456040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1604 b hb (by omega) (by omega)
          else
            if h_51456050 : b < 51456050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1605 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1606 b hb (by omega) (by omega)
      else
        if h_51456090 : b < 51456090 then
          if h_51456070 : b < 51456070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1607 b hb (by omega) (by omega)
          else
            if h_51456080 : b < 51456080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1608 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1609 b hb (by omega) (by omega)
        else
          if h_51456100 : b < 51456100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1610 b hb (by omega) (by omega)
          else
            if h_51456110 : b < 51456110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1611 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1612 b hb (by omega) (by omega)
    else
      if h_51456180 : b < 51456180 then
        if h_51456150 : b < 51456150 then
          if h_51456130 : b < 51456130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1613 b hb (by omega) (by omega)
          else
            if h_51456140 : b < 51456140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1614 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1615 b hb (by omega) (by omega)
        else
          if h_51456160 : b < 51456160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1616 b hb (by omega) (by omega)
          else
            if h_51456170 : b < 51456170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1617 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1618 b hb (by omega) (by omega)
      else
        if h_51456210 : b < 51456210 then
          if h_51456190 : b < 51456190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1619 b hb (by omega) (by omega)
          else
            if h_51456200 : b < 51456200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1620 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1621 b hb (by omega) (by omega)
        else
          if h_51456230 : b < 51456230 then
            if h_51456220 : b < 51456220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1622 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1623 b hb (by omega) (by omega)
          else
            if h_51456240 : b < 51456240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1624 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1625 b hb (by omega) (by omega)
  else
    if h_51456370 : b < 51456370 then
      if h_51456310 : b < 51456310 then
        if h_51456280 : b < 51456280 then
          if h_51456260 : b < 51456260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1626 b hb (by omega) (by omega)
          else
            if h_51456270 : b < 51456270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1627 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1628 b hb (by omega) (by omega)
        else
          if h_51456290 : b < 51456290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1629 b hb (by omega) (by omega)
          else
            if h_51456300 : b < 51456300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1630 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1631 b hb (by omega) (by omega)
      else
        if h_51456340 : b < 51456340 then
          if h_51456320 : b < 51456320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1632 b hb (by omega) (by omega)
          else
            if h_51456330 : b < 51456330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1633 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1634 b hb (by omega) (by omega)
        else
          if h_51456350 : b < 51456350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1635 b hb (by omega) (by omega)
          else
            if h_51456360 : b < 51456360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1636 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1637 b hb (by omega) (by omega)
    else
      if h_51456430 : b < 51456430 then
        if h_51456400 : b < 51456400 then
          if h_51456380 : b < 51456380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1638 b hb (by omega) (by omega)
          else
            if h_51456390 : b < 51456390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1639 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1640 b hb (by omega) (by omega)
        else
          if h_51456410 : b < 51456410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1641 b hb (by omega) (by omega)
          else
            if h_51456420 : b < 51456420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1642 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1643 b hb (by omega) (by omega)
      else
        if h_51456460 : b < 51456460 then
          if h_51456440 : b < 51456440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1644 b hb (by omega) (by omega)
          else
            if h_51456450 : b < 51456450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1645 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1646 b hb (by omega) (by omega)
        else
          if h_51456480 : b < 51456480 then
            if h_51456470 : b < 51456470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1647 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1648 b hb (by omega) (by omega)
          else
            if h_51456490 : b < 51456490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1649 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1650 b hb (by omega) (by omega)
