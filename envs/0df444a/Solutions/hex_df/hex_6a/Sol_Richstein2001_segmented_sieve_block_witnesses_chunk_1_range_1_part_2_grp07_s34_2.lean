-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s34
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T16:08:24.605329+00:00
-- url     : https://prove2.me/submissions/aaa5d5d2-4c61-4f5f-9189-d08bfc56e919

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_3d.hex_29.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1651
import Theorems.hex_da.hex_78.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1652
import Theorems.hex_b5.hex_c4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1653
import Theorems.hex_03.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1654
import Theorems.hex_0a.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1655
import Theorems.hex_47.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1656
import Theorems.hex_6e.hex_f7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1657
import Theorems.hex_89.hex_0a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1658
import Theorems.hex_26.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1659
import Theorems.hex_d5.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1660
import Theorems.hex_73.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1661
import Theorems.hex_07.hex_f3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1662
import Theorems.hex_81.hex_00.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1663
import Theorems.hex_0d.hex_9c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1664
import Theorems.hex_e2.hex_2b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1665
import Theorems.hex_d0.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1666
import Theorems.hex_fa.hex_ef.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1667
import Theorems.hex_44.hex_ea.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1668
import Theorems.hex_86.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1669
import Theorems.hex_d8.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1670
import Theorems.hex_ca.hex_c3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1671
import Theorems.hex_25.hex_3d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1672
import Theorems.hex_8f.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1673
import Theorems.hex_f3.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1674
import Theorems.hex_ab.hex_30.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1675
import Theorems.hex_29.hex_49.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1676
import Theorems.hex_ad.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1677
import Theorems.hex_d4.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1678
import Theorems.hex_67.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1679
import Theorems.hex_5c.hex_8e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1680
import Theorems.hex_b0.hex_91.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1681
import Theorems.hex_d0.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1682
import Theorems.hex_3c.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1683
import Theorems.hex_5c.hex_ad.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1684
import Theorems.hex_5a.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1685
import Theorems.hex_18.hex_c3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1686
import Theorems.hex_49.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1687
import Theorems.hex_73.hex_94.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1688
import Theorems.hex_58.hex_6a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1689
import Theorems.hex_85.hex_f3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1690
import Theorems.hex_6f.hex_bd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1691
import Theorems.hex_44.hex_08.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1692
import Theorems.hex_a1.hex_65.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1693
import Theorems.hex_dc.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1694
import Theorems.hex_6f.hex_27.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1695
import Theorems.hex_7d.hex_5e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1696
import Theorems.hex_c8.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1697
import Theorems.hex_54.hex_6d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1698
import Theorems.hex_58.hex_5a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1699
import Theorems.hex_99.hex_c6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1700

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51256500 <= b) (hhi : b < 51257000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51256750 : b < 51256750 then
    if h_51256620 : b < 51256620 then
      if h_51256560 : b < 51256560 then
        if h_51256530 : b < 51256530 then
          if h_51256510 : b < 51256510 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1651 b hb (by omega) (by omega)
          else
            if h_51256520 : b < 51256520 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1652 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1653 b hb (by omega) (by omega)
        else
          if h_51256540 : b < 51256540 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1654 b hb (by omega) (by omega)
          else
            if h_51256550 : b < 51256550 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1655 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1656 b hb (by omega) (by omega)
      else
        if h_51256590 : b < 51256590 then
          if h_51256570 : b < 51256570 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1657 b hb (by omega) (by omega)
          else
            if h_51256580 : b < 51256580 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1658 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1659 b hb (by omega) (by omega)
        else
          if h_51256600 : b < 51256600 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1660 b hb (by omega) (by omega)
          else
            if h_51256610 : b < 51256610 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1661 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1662 b hb (by omega) (by omega)
    else
      if h_51256680 : b < 51256680 then
        if h_51256650 : b < 51256650 then
          if h_51256630 : b < 51256630 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1663 b hb (by omega) (by omega)
          else
            if h_51256640 : b < 51256640 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1664 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1665 b hb (by omega) (by omega)
        else
          if h_51256660 : b < 51256660 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1666 b hb (by omega) (by omega)
          else
            if h_51256670 : b < 51256670 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1667 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1668 b hb (by omega) (by omega)
      else
        if h_51256710 : b < 51256710 then
          if h_51256690 : b < 51256690 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1669 b hb (by omega) (by omega)
          else
            if h_51256700 : b < 51256700 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1670 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1671 b hb (by omega) (by omega)
        else
          if h_51256730 : b < 51256730 then
            if h_51256720 : b < 51256720 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1672 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1673 b hb (by omega) (by omega)
          else
            if h_51256740 : b < 51256740 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1674 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1675 b hb (by omega) (by omega)
  else
    if h_51256870 : b < 51256870 then
      if h_51256810 : b < 51256810 then
        if h_51256780 : b < 51256780 then
          if h_51256760 : b < 51256760 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1676 b hb (by omega) (by omega)
          else
            if h_51256770 : b < 51256770 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1677 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1678 b hb (by omega) (by omega)
        else
          if h_51256790 : b < 51256790 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1679 b hb (by omega) (by omega)
          else
            if h_51256800 : b < 51256800 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1680 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1681 b hb (by omega) (by omega)
      else
        if h_51256840 : b < 51256840 then
          if h_51256820 : b < 51256820 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1682 b hb (by omega) (by omega)
          else
            if h_51256830 : b < 51256830 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1683 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1684 b hb (by omega) (by omega)
        else
          if h_51256850 : b < 51256850 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1685 b hb (by omega) (by omega)
          else
            if h_51256860 : b < 51256860 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1686 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1687 b hb (by omega) (by omega)
    else
      if h_51256930 : b < 51256930 then
        if h_51256900 : b < 51256900 then
          if h_51256880 : b < 51256880 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1688 b hb (by omega) (by omega)
          else
            if h_51256890 : b < 51256890 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1689 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1690 b hb (by omega) (by omega)
        else
          if h_51256910 : b < 51256910 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1691 b hb (by omega) (by omega)
          else
            if h_51256920 : b < 51256920 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1692 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1693 b hb (by omega) (by omega)
      else
        if h_51256960 : b < 51256960 then
          if h_51256940 : b < 51256940 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1694 b hb (by omega) (by omega)
          else
            if h_51256950 : b < 51256950 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1695 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1696 b hb (by omega) (by omega)
        else
          if h_51256980 : b < 51256980 then
            if h_51256970 : b < 51256970 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1697 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1698 b hb (by omega) (by omega)
          else
            if h_51256990 : b < 51256990 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1699 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1700 b hb (by omega) (by omega)
