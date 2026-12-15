-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_grp18
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T04:52:08.230817+00:00
-- url     : https://prove2.me/submissions/91ec7cae-632d-4c80-82ae-42f695b71565

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_be.hex_e6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0851
import Theorems.hex_26.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0852
import Theorems.hex_8d.hex_85.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0853
import Theorems.hex_64.hex_38.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0854
import Theorems.hex_a6.hex_11.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0855
import Theorems.hex_65.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0856
import Theorems.hex_1e.hex_a6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0857
import Theorems.hex_85.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0858
import Theorems.hex_c7.hex_85.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0859
import Theorems.hex_05.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0860
import Theorems.hex_91.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0861
import Theorems.hex_fd.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0862
import Theorems.hex_0d.hex_47.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0863
import Theorems.hex_0c.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0864
import Theorems.hex_d4.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0865
import Theorems.hex_dc.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0866
import Theorems.hex_c5.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0867
import Theorems.hex_66.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0868
import Theorems.hex_2d.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0869
import Theorems.hex_ac.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0870
import Theorems.hex_2d.hex_e1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0871
import Theorems.hex_4b.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0872
import Theorems.hex_07.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0873
import Theorems.hex_c1.hex_e5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0874
import Theorems.hex_52.hex_33.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0875
import Theorems.hex_00.hex_21.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0876
import Theorems.hex_3e.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0877
import Theorems.hex_53.hex_d0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0878
import Theorems.hex_fe.hex_0a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0879
import Theorems.hex_14.hex_fa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0880
import Theorems.hex_63.hex_05.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0881
import Theorems.hex_19.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0882
import Theorems.hex_de.hex_48.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0883
import Theorems.hex_91.hex_3d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0884
import Theorems.hex_67.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0885
import Theorems.hex_59.hex_ab.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0886
import Theorems.hex_17.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0887
import Theorems.hex_59.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0888
import Theorems.hex_63.hex_e1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0889
import Theorems.hex_01.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0890
import Theorems.hex_35.hex_43.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0891
import Theorems.hex_9f.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0892
import Theorems.hex_a0.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0893
import Theorems.hex_c7.hex_66.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0894
import Theorems.hex_cd.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0895
import Theorems.hex_35.hex_69.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0896
import Theorems.hex_1f.hex_e7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0897
import Theorems.hex_28.hex_02.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0898
import Theorems.hex_9a.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0899
import Theorems.hex_d4.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0900

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50008500 <= b) (hhi : b < 50009000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_50008750 : b < 50008750 then
    if h_50008620 : b < 50008620 then
      if h_50008560 : b < 50008560 then
        if h_50008530 : b < 50008530 then
          if h_50008510 : b < 50008510 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0851 b hb (by omega) (by omega)
          else
            if h_50008520 : b < 50008520 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0852 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0853 b hb (by omega) (by omega)
        else
          if h_50008540 : b < 50008540 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0854 b hb (by omega) (by omega)
          else
            if h_50008550 : b < 50008550 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0855 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0856 b hb (by omega) (by omega)
      else
        if h_50008590 : b < 50008590 then
          if h_50008570 : b < 50008570 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0857 b hb (by omega) (by omega)
          else
            if h_50008580 : b < 50008580 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0858 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0859 b hb (by omega) (by omega)
        else
          if h_50008600 : b < 50008600 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0860 b hb (by omega) (by omega)
          else
            if h_50008610 : b < 50008610 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0861 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0862 b hb (by omega) (by omega)
    else
      if h_50008680 : b < 50008680 then
        if h_50008650 : b < 50008650 then
          if h_50008630 : b < 50008630 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0863 b hb (by omega) (by omega)
          else
            if h_50008640 : b < 50008640 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0864 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0865 b hb (by omega) (by omega)
        else
          if h_50008660 : b < 50008660 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0866 b hb (by omega) (by omega)
          else
            if h_50008670 : b < 50008670 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0867 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0868 b hb (by omega) (by omega)
      else
        if h_50008710 : b < 50008710 then
          if h_50008690 : b < 50008690 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0869 b hb (by omega) (by omega)
          else
            if h_50008700 : b < 50008700 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0870 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0871 b hb (by omega) (by omega)
        else
          if h_50008730 : b < 50008730 then
            if h_50008720 : b < 50008720 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0872 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0873 b hb (by omega) (by omega)
          else
            if h_50008740 : b < 50008740 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0874 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0875 b hb (by omega) (by omega)
  else
    if h_50008870 : b < 50008870 then
      if h_50008810 : b < 50008810 then
        if h_50008780 : b < 50008780 then
          if h_50008760 : b < 50008760 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0876 b hb (by omega) (by omega)
          else
            if h_50008770 : b < 50008770 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0877 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0878 b hb (by omega) (by omega)
        else
          if h_50008790 : b < 50008790 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0879 b hb (by omega) (by omega)
          else
            if h_50008800 : b < 50008800 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0880 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0881 b hb (by omega) (by omega)
      else
        if h_50008840 : b < 50008840 then
          if h_50008820 : b < 50008820 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0882 b hb (by omega) (by omega)
          else
            if h_50008830 : b < 50008830 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0883 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0884 b hb (by omega) (by omega)
        else
          if h_50008850 : b < 50008850 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0885 b hb (by omega) (by omega)
          else
            if h_50008860 : b < 50008860 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0886 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0887 b hb (by omega) (by omega)
    else
      if h_50008930 : b < 50008930 then
        if h_50008900 : b < 50008900 then
          if h_50008880 : b < 50008880 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0888 b hb (by omega) (by omega)
          else
            if h_50008890 : b < 50008890 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0889 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0890 b hb (by omega) (by omega)
        else
          if h_50008910 : b < 50008910 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0891 b hb (by omega) (by omega)
          else
            if h_50008920 : b < 50008920 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0892 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0893 b hb (by omega) (by omega)
      else
        if h_50008960 : b < 50008960 then
          if h_50008940 : b < 50008940 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0894 b hb (by omega) (by omega)
          else
            if h_50008950 : b < 50008950 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0895 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0896 b hb (by omega) (by omega)
        else
          if h_50008980 : b < 50008980 then
            if h_50008970 : b < 50008970 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0897 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0898 b hb (by omega) (by omega)
          else
            if h_50008990 : b < 50008990 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0899 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0900 b hb (by omega) (by omega)
