-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s35
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T04:29:52.93206+00:00
-- url     : https://prove2.me/submissions/d1c38436-5430-4fe2-b915-9f756cd9a126

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_c8.hex_9f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1701
import Theorems.hex_7d.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1702
import Theorems.hex_7b.hex_b0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1703
import Theorems.hex_b9.hex_f9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1704
import Theorems.hex_f7.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1705
import Theorems.hex_a5.hex_08.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1706
import Theorems.hex_95.hex_57.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1707
import Theorems.hex_0d.hex_23.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1708
import Theorems.hex_c6.hex_58.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1709
import Theorems.hex_fa.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1710
import Theorems.hex_bc.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1711
import Theorems.hex_e3.hex_65.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1712
import Theorems.hex_81.hex_03.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1713
import Theorems.hex_ac.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1714
import Theorems.hex_8a.hex_52.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1715
import Theorems.hex_c5.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1716
import Theorems.hex_d9.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1717
import Theorems.hex_1b.hex_54.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1718
import Theorems.hex_17.hex_fc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1719
import Theorems.hex_3d.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1720
import Theorems.hex_dd.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1721
import Theorems.hex_32.hex_d6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1722
import Theorems.hex_7d.hex_54.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1723
import Theorems.hex_7b.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1724
import Theorems.hex_e9.hex_7e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1725
import Theorems.hex_60.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1726
import Theorems.hex_89.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1727
import Theorems.hex_cb.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1728
import Theorems.hex_43.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1729
import Theorems.hex_af.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1730
import Theorems.hex_20.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1731
import Theorems.hex_d0.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1732
import Theorems.hex_be.hex_98.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1733
import Theorems.hex_16.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1734
import Theorems.hex_4c.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1735
import Theorems.hex_4a.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1736
import Theorems.hex_26.hex_5e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1737
import Theorems.hex_32.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1738
import Theorems.hex_da.hex_ff.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1739
import Theorems.hex_19.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1740
import Theorems.hex_39.hex_4c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1741
import Theorems.hex_67.hex_07.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1742
import Theorems.hex_2b.hex_27.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1743
import Theorems.hex_5d.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1744
import Theorems.hex_dd.hex_e6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1745
import Theorems.hex_43.hex_69.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1746
import Theorems.hex_3a.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1747
import Theorems.hex_08.hex_b1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1748
import Theorems.hex_b8.hex_88.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1749
import Theorems.hex_9e.hex_11.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1750

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51577000 <= b) (hhi : b < 51577500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51577250 : b < 51577250 then
    if h_51577120 : b < 51577120 then
      if h_51577060 : b < 51577060 then
        if h_51577030 : b < 51577030 then
          if h_51577010 : b < 51577010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1701 b hb (by omega) (by omega)
          else
            if h_51577020 : b < 51577020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1702 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1703 b hb (by omega) (by omega)
        else
          if h_51577040 : b < 51577040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1704 b hb (by omega) (by omega)
          else
            if h_51577050 : b < 51577050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1705 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1706 b hb (by omega) (by omega)
      else
        if h_51577090 : b < 51577090 then
          if h_51577070 : b < 51577070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1707 b hb (by omega) (by omega)
          else
            if h_51577080 : b < 51577080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1708 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1709 b hb (by omega) (by omega)
        else
          if h_51577100 : b < 51577100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1710 b hb (by omega) (by omega)
          else
            if h_51577110 : b < 51577110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1711 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1712 b hb (by omega) (by omega)
    else
      if h_51577180 : b < 51577180 then
        if h_51577150 : b < 51577150 then
          if h_51577130 : b < 51577130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1713 b hb (by omega) (by omega)
          else
            if h_51577140 : b < 51577140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1714 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1715 b hb (by omega) (by omega)
        else
          if h_51577160 : b < 51577160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1716 b hb (by omega) (by omega)
          else
            if h_51577170 : b < 51577170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1717 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1718 b hb (by omega) (by omega)
      else
        if h_51577210 : b < 51577210 then
          if h_51577190 : b < 51577190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1719 b hb (by omega) (by omega)
          else
            if h_51577200 : b < 51577200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1720 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1721 b hb (by omega) (by omega)
        else
          if h_51577230 : b < 51577230 then
            if h_51577220 : b < 51577220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1722 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1723 b hb (by omega) (by omega)
          else
            if h_51577240 : b < 51577240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1724 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1725 b hb (by omega) (by omega)
  else
    if h_51577370 : b < 51577370 then
      if h_51577310 : b < 51577310 then
        if h_51577280 : b < 51577280 then
          if h_51577260 : b < 51577260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1726 b hb (by omega) (by omega)
          else
            if h_51577270 : b < 51577270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1727 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1728 b hb (by omega) (by omega)
        else
          if h_51577290 : b < 51577290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1729 b hb (by omega) (by omega)
          else
            if h_51577300 : b < 51577300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1730 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1731 b hb (by omega) (by omega)
      else
        if h_51577340 : b < 51577340 then
          if h_51577320 : b < 51577320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1732 b hb (by omega) (by omega)
          else
            if h_51577330 : b < 51577330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1733 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1734 b hb (by omega) (by omega)
        else
          if h_51577350 : b < 51577350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1735 b hb (by omega) (by omega)
          else
            if h_51577360 : b < 51577360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1736 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1737 b hb (by omega) (by omega)
    else
      if h_51577430 : b < 51577430 then
        if h_51577400 : b < 51577400 then
          if h_51577380 : b < 51577380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1738 b hb (by omega) (by omega)
          else
            if h_51577390 : b < 51577390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1739 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1740 b hb (by omega) (by omega)
        else
          if h_51577410 : b < 51577410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1741 b hb (by omega) (by omega)
          else
            if h_51577420 : b < 51577420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1742 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1743 b hb (by omega) (by omega)
      else
        if h_51577460 : b < 51577460 then
          if h_51577440 : b < 51577440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1744 b hb (by omega) (by omega)
          else
            if h_51577450 : b < 51577450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1745 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1746 b hb (by omega) (by omega)
        else
          if h_51577480 : b < 51577480 then
            if h_51577470 : b < 51577470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1747 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1748 b hb (by omega) (by omega)
          else
            if h_51577490 : b < 51577490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1749 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1750 b hb (by omega) (by omega)
