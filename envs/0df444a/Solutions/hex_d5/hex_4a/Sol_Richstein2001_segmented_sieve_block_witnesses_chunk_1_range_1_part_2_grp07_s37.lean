-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s37
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-12T00:45:07.053592+00:00
-- url     : https://prove2.me/submissions/2e0db6d2-4253-450c-9e19-0de8a0a80b09

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_5e.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1801
import Theorems.hex_75.hex_7b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1802
import Theorems.hex_0e.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1803
import Theorems.hex_d0.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1804
import Theorems.hex_20.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1805
import Theorems.hex_c0.hex_2b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1806
import Theorems.hex_27.hex_3d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1807
import Theorems.hex_c1.hex_6d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1808
import Theorems.hex_f0.hex_85.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1809
import Theorems.hex_db.hex_47.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1810
import Theorems.hex_b0.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1811
import Theorems.hex_15.hex_76.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1812
import Theorems.hex_c2.hex_f9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1813
import Theorems.hex_89.hex_e6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1814
import Theorems.hex_59.hex_b0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1815
import Theorems.hex_43.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1816
import Theorems.hex_e7.hex_27.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1817
import Theorems.hex_b8.hex_9c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1818
import Theorems.hex_a7.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1819
import Theorems.hex_0b.hex_d6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1820
import Theorems.hex_62.hex_1b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1821
import Theorems.hex_9e.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1822
import Theorems.hex_5f.hex_b2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1823
import Theorems.hex_81.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1824
import Theorems.hex_d5.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1825
import Theorems.hex_76.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1826
import Theorems.hex_c1.hex_99.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1827
import Theorems.hex_2d.hex_22.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1828
import Theorems.hex_c2.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1829
import Theorems.hex_c8.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1830
import Theorems.hex_1a.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1831
import Theorems.hex_91.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1832
import Theorems.hex_d9.hex_e9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1833
import Theorems.hex_63.hex_ec.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1834
import Theorems.hex_c8.hex_23.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1835
import Theorems.hex_c6.hex_2e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1836
import Theorems.hex_0e.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1837
import Theorems.hex_57.hex_92.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1838
import Theorems.hex_16.hex_43.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1839
import Theorems.hex_bc.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1840
import Theorems.hex_98.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1841
import Theorems.hex_80.hex_2e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1842
import Theorems.hex_ab.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1843
import Theorems.hex_e4.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1844
import Theorems.hex_74.hex_bf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1845
import Theorems.hex_33.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1846
import Theorems.hex_b9.hex_54.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1847
import Theorems.hex_92.hex_f4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1848
import Theorems.hex_3a.hex_c7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1849
import Theorems.hex_00.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1850

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s37` (blocks [51258000, 51258500)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51258000 <= b) (hhi : b < 51258500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 51258250 with h24 | h24
  · rcases Nat.lt_or_ge b 51258130 with h12 | h12
    · rcases Nat.lt_or_ge b 51258070 with h6 | h6
      · rcases Nat.lt_or_ge b 51258040 with h3 | h3
        · rcases Nat.lt_or_ge b 51258020 with h1 | h1
          · rcases Nat.lt_or_ge b 51258010 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1801 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1802 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51258030 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1803 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1804 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51258060 with h5 | h5
          · rcases Nat.lt_or_ge b 51258050 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1805 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1806 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1807 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51258100 with h9 | h9
        · rcases Nat.lt_or_ge b 51258090 with h8 | h8
          · rcases Nat.lt_or_ge b 51258080 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1808 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1809 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1810 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51258120 with h11 | h11
          · rcases Nat.lt_or_ge b 51258110 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1811 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1812 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1813 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51258190 with h18 | h18
      · rcases Nat.lt_or_ge b 51258160 with h15 | h15
        · rcases Nat.lt_or_ge b 51258150 with h14 | h14
          · rcases Nat.lt_or_ge b 51258140 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1814 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1815 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1816 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51258180 with h17 | h17
          · rcases Nat.lt_or_ge b 51258170 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1817 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1818 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1819 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51258220 with h21 | h21
        · rcases Nat.lt_or_ge b 51258210 with h20 | h20
          · rcases Nat.lt_or_ge b 51258200 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1820 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1821 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1822 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51258240 with h23 | h23
          · rcases Nat.lt_or_ge b 51258230 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1823 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1824 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1825 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 51258380 with h37 | h37
    · rcases Nat.lt_or_ge b 51258320 with h31 | h31
      · rcases Nat.lt_or_ge b 51258290 with h28 | h28
        · rcases Nat.lt_or_ge b 51258270 with h26 | h26
          · rcases Nat.lt_or_ge b 51258260 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1826 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1827 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51258280 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1828 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1829 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51258310 with h30 | h30
          · rcases Nat.lt_or_ge b 51258300 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1830 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1831 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1832 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51258350 with h34 | h34
        · rcases Nat.lt_or_ge b 51258340 with h33 | h33
          · rcases Nat.lt_or_ge b 51258330 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1833 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1834 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1835 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51258370 with h36 | h36
          · rcases Nat.lt_or_ge b 51258360 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1836 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1837 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1838 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51258440 with h43 | h43
      · rcases Nat.lt_or_ge b 51258410 with h40 | h40
        · rcases Nat.lt_or_ge b 51258400 with h39 | h39
          · rcases Nat.lt_or_ge b 51258390 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1839 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1840 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1841 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51258430 with h42 | h42
          · rcases Nat.lt_or_ge b 51258420 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1842 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1843 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1844 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51258470 with h46 | h46
        · rcases Nat.lt_or_ge b 51258460 with h45 | h45
          · rcases Nat.lt_or_ge b 51258450 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1845 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1846 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1847 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51258490 with h48 | h48
          · rcases Nat.lt_or_ge b 51258480 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1848 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1849 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1850 b hb (by omega) (by omega)
