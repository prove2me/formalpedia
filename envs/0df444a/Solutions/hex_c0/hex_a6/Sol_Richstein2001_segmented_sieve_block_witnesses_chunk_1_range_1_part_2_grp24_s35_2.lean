-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s35
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:07:16.276249+00:00
-- url     : https://prove2.me/submissions/fbe51e93-6fbd-48bf-bdb2-89c89ed321f6

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_73.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1701
import Theorems.hex_9b.hex_ec.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1702
import Theorems.hex_17.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1703
import Theorems.hex_e8.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1704
import Theorems.hex_19.hex_ad.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1705
import Theorems.hex_d9.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1706
import Theorems.hex_54.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1707
import Theorems.hex_db.hex_ec.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1708
import Theorems.hex_10.hex_6b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1709
import Theorems.hex_9f.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1710
import Theorems.hex_3b.hex_34.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1711
import Theorems.hex_c4.hex_8e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1712
import Theorems.hex_13.hex_c6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1713
import Theorems.hex_77.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1714
import Theorems.hex_6b.hex_23.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1715
import Theorems.hex_64.hex_ad.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1716
import Theorems.hex_ff.hex_78.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1717
import Theorems.hex_c5.hex_47.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1718
import Theorems.hex_8d.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1719
import Theorems.hex_5f.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1720
import Theorems.hex_24.hex_e7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1721
import Theorems.hex_e3.hex_58.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1722
import Theorems.hex_1f.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1723
import Theorems.hex_64.hex_c9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1724
import Theorems.hex_92.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1725
import Theorems.hex_e4.hex_78.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1726
import Theorems.hex_0e.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1727
import Theorems.hex_65.hex_08.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1728
import Theorems.hex_6c.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1729
import Theorems.hex_0b.hex_c7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1730
import Theorems.hex_3a.hex_57.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1731
import Theorems.hex_d4.hex_47.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1732
import Theorems.hex_87.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1733
import Theorems.hex_46.hex_7b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1734
import Theorems.hex_ec.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1735
import Theorems.hex_b2.hex_3e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1736
import Theorems.hex_bf.hex_ee.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1737
import Theorems.hex_2a.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1738
import Theorems.hex_2d.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1739
import Theorems.hex_5c.hex_d6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1740
import Theorems.hex_41.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1741
import Theorems.hex_8c.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1742
import Theorems.hex_c1.hex_ab.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1743
import Theorems.hex_af.hex_69.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1744
import Theorems.hex_d6.hex_48.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1745
import Theorems.hex_06.hex_ff.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1746
import Theorems.hex_d5.hex_4c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1747
import Theorems.hex_fa.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1748
import Theorems.hex_c7.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1749
import Theorems.hex_77.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1750

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51937000 <= b) (hhi : b < 51937500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51937250 : b < 51937250 then
    if h_51937120 : b < 51937120 then
      if h_51937060 : b < 51937060 then
        if h_51937030 : b < 51937030 then
          if h_51937010 : b < 51937010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1701 b hb (by omega) (by omega)
          else
            if h_51937020 : b < 51937020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1702 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1703 b hb (by omega) (by omega)
        else
          if h_51937040 : b < 51937040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1704 b hb (by omega) (by omega)
          else
            if h_51937050 : b < 51937050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1705 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1706 b hb (by omega) (by omega)
      else
        if h_51937090 : b < 51937090 then
          if h_51937070 : b < 51937070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1707 b hb (by omega) (by omega)
          else
            if h_51937080 : b < 51937080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1708 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1709 b hb (by omega) (by omega)
        else
          if h_51937100 : b < 51937100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1710 b hb (by omega) (by omega)
          else
            if h_51937110 : b < 51937110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1711 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1712 b hb (by omega) (by omega)
    else
      if h_51937180 : b < 51937180 then
        if h_51937150 : b < 51937150 then
          if h_51937130 : b < 51937130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1713 b hb (by omega) (by omega)
          else
            if h_51937140 : b < 51937140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1714 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1715 b hb (by omega) (by omega)
        else
          if h_51937160 : b < 51937160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1716 b hb (by omega) (by omega)
          else
            if h_51937170 : b < 51937170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1717 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1718 b hb (by omega) (by omega)
      else
        if h_51937210 : b < 51937210 then
          if h_51937190 : b < 51937190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1719 b hb (by omega) (by omega)
          else
            if h_51937200 : b < 51937200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1720 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1721 b hb (by omega) (by omega)
        else
          if h_51937230 : b < 51937230 then
            if h_51937220 : b < 51937220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1722 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1723 b hb (by omega) (by omega)
          else
            if h_51937240 : b < 51937240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1724 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1725 b hb (by omega) (by omega)
  else
    if h_51937370 : b < 51937370 then
      if h_51937310 : b < 51937310 then
        if h_51937280 : b < 51937280 then
          if h_51937260 : b < 51937260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1726 b hb (by omega) (by omega)
          else
            if h_51937270 : b < 51937270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1727 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1728 b hb (by omega) (by omega)
        else
          if h_51937290 : b < 51937290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1729 b hb (by omega) (by omega)
          else
            if h_51937300 : b < 51937300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1730 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1731 b hb (by omega) (by omega)
      else
        if h_51937340 : b < 51937340 then
          if h_51937320 : b < 51937320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1732 b hb (by omega) (by omega)
          else
            if h_51937330 : b < 51937330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1733 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1734 b hb (by omega) (by omega)
        else
          if h_51937350 : b < 51937350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1735 b hb (by omega) (by omega)
          else
            if h_51937360 : b < 51937360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1736 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1737 b hb (by omega) (by omega)
    else
      if h_51937430 : b < 51937430 then
        if h_51937400 : b < 51937400 then
          if h_51937380 : b < 51937380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1738 b hb (by omega) (by omega)
          else
            if h_51937390 : b < 51937390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1739 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1740 b hb (by omega) (by omega)
        else
          if h_51937410 : b < 51937410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1741 b hb (by omega) (by omega)
          else
            if h_51937420 : b < 51937420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1742 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1743 b hb (by omega) (by omega)
      else
        if h_51937460 : b < 51937460 then
          if h_51937440 : b < 51937440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1744 b hb (by omega) (by omega)
          else
            if h_51937450 : b < 51937450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1745 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1746 b hb (by omega) (by omega)
        else
          if h_51937480 : b < 51937480 then
            if h_51937470 : b < 51937470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1747 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1748 b hb (by omega) (by omega)
          else
            if h_51937490 : b < 51937490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1749 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1750 b hb (by omega) (by omega)
