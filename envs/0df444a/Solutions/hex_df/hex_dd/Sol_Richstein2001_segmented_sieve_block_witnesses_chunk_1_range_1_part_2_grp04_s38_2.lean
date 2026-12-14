-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_s38
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T15:58:53.697646+00:00
-- url     : https://prove2.me/submissions/01e5d78d-96f0-4026-807f-9a09efd74230

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_38.hex_e5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1851
import Theorems.hex_bc.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1852
import Theorems.hex_3d.hex_34.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1853
import Theorems.hex_13.hex_ef.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1854
import Theorems.hex_8e.hex_9f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1855
import Theorems.hex_61.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1856
import Theorems.hex_75.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1857
import Theorems.hex_15.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1858
import Theorems.hex_2b.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1859
import Theorems.hex_77.hex_5f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1860
import Theorems.hex_6d.hex_5e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1861
import Theorems.hex_4b.hex_bf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1862
import Theorems.hex_ee.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1863
import Theorems.hex_83.hex_4d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1864
import Theorems.hex_e1.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1865
import Theorems.hex_12.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1866
import Theorems.hex_cc.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1867
import Theorems.hex_36.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1868
import Theorems.hex_1a.hex_39.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1869
import Theorems.hex_8d.hex_29.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1870
import Theorems.hex_a1.hex_99.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1871
import Theorems.hex_b1.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1872
import Theorems.hex_83.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1873
import Theorems.hex_f9.hex_fb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1874
import Theorems.hex_92.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1875
import Theorems.hex_59.hex_29.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1876
import Theorems.hex_0a.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1877
import Theorems.hex_4e.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1878
import Theorems.hex_85.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1879
import Theorems.hex_57.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1880
import Theorems.hex_6b.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1881
import Theorems.hex_27.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1882
import Theorems.hex_13.hex_f1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1883
import Theorems.hex_34.hex_30.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1884
import Theorems.hex_5e.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1885
import Theorems.hex_4f.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1886
import Theorems.hex_1a.hex_90.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1887
import Theorems.hex_3c.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1888
import Theorems.hex_a2.hex_a7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1889
import Theorems.hex_db.hex_9f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1890
import Theorems.hex_79.hex_21.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1891
import Theorems.hex_38.hex_fa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1892
import Theorems.hex_29.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1893
import Theorems.hex_ae.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1894
import Theorems.hex_93.hex_47.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1895
import Theorems.hex_ba.hex_9f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1896
import Theorems.hex_ee.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1897
import Theorems.hex_7a.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1898
import Theorems.hex_5a.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1899
import Theorems.hex_1e.hex_ee.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1900

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51138500 <= b) (hhi : b < 51139000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51138750 : b < 51138750 then
    if h_51138620 : b < 51138620 then
      if h_51138560 : b < 51138560 then
        if h_51138530 : b < 51138530 then
          if h_51138510 : b < 51138510 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1851 b hb (by omega) (by omega)
          else
            if h_51138520 : b < 51138520 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1852 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1853 b hb (by omega) (by omega)
        else
          if h_51138540 : b < 51138540 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1854 b hb (by omega) (by omega)
          else
            if h_51138550 : b < 51138550 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1855 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1856 b hb (by omega) (by omega)
      else
        if h_51138590 : b < 51138590 then
          if h_51138570 : b < 51138570 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1857 b hb (by omega) (by omega)
          else
            if h_51138580 : b < 51138580 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1858 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1859 b hb (by omega) (by omega)
        else
          if h_51138600 : b < 51138600 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1860 b hb (by omega) (by omega)
          else
            if h_51138610 : b < 51138610 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1861 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1862 b hb (by omega) (by omega)
    else
      if h_51138680 : b < 51138680 then
        if h_51138650 : b < 51138650 then
          if h_51138630 : b < 51138630 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1863 b hb (by omega) (by omega)
          else
            if h_51138640 : b < 51138640 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1864 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1865 b hb (by omega) (by omega)
        else
          if h_51138660 : b < 51138660 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1866 b hb (by omega) (by omega)
          else
            if h_51138670 : b < 51138670 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1867 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1868 b hb (by omega) (by omega)
      else
        if h_51138710 : b < 51138710 then
          if h_51138690 : b < 51138690 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1869 b hb (by omega) (by omega)
          else
            if h_51138700 : b < 51138700 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1870 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1871 b hb (by omega) (by omega)
        else
          if h_51138730 : b < 51138730 then
            if h_51138720 : b < 51138720 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1872 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1873 b hb (by omega) (by omega)
          else
            if h_51138740 : b < 51138740 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1874 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1875 b hb (by omega) (by omega)
  else
    if h_51138870 : b < 51138870 then
      if h_51138810 : b < 51138810 then
        if h_51138780 : b < 51138780 then
          if h_51138760 : b < 51138760 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1876 b hb (by omega) (by omega)
          else
            if h_51138770 : b < 51138770 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1877 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1878 b hb (by omega) (by omega)
        else
          if h_51138790 : b < 51138790 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1879 b hb (by omega) (by omega)
          else
            if h_51138800 : b < 51138800 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1880 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1881 b hb (by omega) (by omega)
      else
        if h_51138840 : b < 51138840 then
          if h_51138820 : b < 51138820 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1882 b hb (by omega) (by omega)
          else
            if h_51138830 : b < 51138830 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1883 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1884 b hb (by omega) (by omega)
        else
          if h_51138850 : b < 51138850 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1885 b hb (by omega) (by omega)
          else
            if h_51138860 : b < 51138860 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1886 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1887 b hb (by omega) (by omega)
    else
      if h_51138930 : b < 51138930 then
        if h_51138900 : b < 51138900 then
          if h_51138880 : b < 51138880 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1888 b hb (by omega) (by omega)
          else
            if h_51138890 : b < 51138890 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1889 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1890 b hb (by omega) (by omega)
        else
          if h_51138910 : b < 51138910 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1891 b hb (by omega) (by omega)
          else
            if h_51138920 : b < 51138920 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1892 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1893 b hb (by omega) (by omega)
      else
        if h_51138960 : b < 51138960 then
          if h_51138940 : b < 51138940 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1894 b hb (by omega) (by omega)
          else
            if h_51138950 : b < 51138950 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1895 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1896 b hb (by omega) (by omega)
        else
          if h_51138980 : b < 51138980 then
            if h_51138970 : b < 51138970 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1897 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1898 b hb (by omega) (by omega)
          else
            if h_51138990 : b < 51138990 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1899 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k1900 b hb (by omega) (by omega)
