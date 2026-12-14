-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_s80
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T16:17:28.279307+00:00
-- url     : https://prove2.me/submissions/129637d0-2111-43dc-8acf-8f833b33591b

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_a2.hex_df.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3951
import Theorems.hex_d8.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3952
import Theorems.hex_4d.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3953
import Theorems.hex_f1.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3954
import Theorems.hex_fd.hex_60.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3955
import Theorems.hex_4d.hex_f4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3956
import Theorems.hex_e4.hex_f8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3957
import Theorems.hex_03.hex_9d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3958
import Theorems.hex_39.hex_63.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3959
import Theorems.hex_dc.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3960
import Theorems.hex_85.hex_14.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3961
import Theorems.hex_bf.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3962
import Theorems.hex_b7.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3963
import Theorems.hex_2a.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3964
import Theorems.hex_6f.hex_05.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3965
import Theorems.hex_71.hex_80.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3966
import Theorems.hex_b1.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3967
import Theorems.hex_4a.hex_92.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3968
import Theorems.hex_5f.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3969
import Theorems.hex_49.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3970
import Theorems.hex_9b.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3971
import Theorems.hex_b1.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3972
import Theorems.hex_41.hex_4c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3973
import Theorems.hex_e6.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3974
import Theorems.hex_ac.hex_df.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3975
import Theorems.hex_8e.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3976
import Theorems.hex_78.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3977
import Theorems.hex_b7.hex_c3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3978
import Theorems.hex_96.hex_b3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3979
import Theorems.hex_0d.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3980
import Theorems.hex_06.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3981
import Theorems.hex_61.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3982
import Theorems.hex_25.hex_1b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3983
import Theorems.hex_96.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3984
import Theorems.hex_22.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3985
import Theorems.hex_4b.hex_23.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3986
import Theorems.hex_29.hex_57.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3987
import Theorems.hex_a4.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3988
import Theorems.hex_7a.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3989
import Theorems.hex_0a.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3990
import Theorems.hex_12.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3991
import Theorems.hex_66.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3992
import Theorems.hex_b9.hex_56.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3993
import Theorems.hex_e0.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3994
import Theorems.hex_fc.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3995
import Theorems.hex_14.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3996
import Theorems.hex_4a.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3997
import Theorems.hex_50.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3998
import Theorems.hex_2a.hex_04.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3999
import Theorems.hex_66.hex_ad.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k4000

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51399500 <= b) (hhi : b < 51400000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51399750 : b < 51399750 then
    if h_51399620 : b < 51399620 then
      if h_51399560 : b < 51399560 then
        if h_51399530 : b < 51399530 then
          if h_51399510 : b < 51399510 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3951 b hb (by omega) (by omega)
          else
            if h_51399520 : b < 51399520 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3952 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3953 b hb (by omega) (by omega)
        else
          if h_51399540 : b < 51399540 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3954 b hb (by omega) (by omega)
          else
            if h_51399550 : b < 51399550 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3955 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3956 b hb (by omega) (by omega)
      else
        if h_51399590 : b < 51399590 then
          if h_51399570 : b < 51399570 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3957 b hb (by omega) (by omega)
          else
            if h_51399580 : b < 51399580 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3958 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3959 b hb (by omega) (by omega)
        else
          if h_51399600 : b < 51399600 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3960 b hb (by omega) (by omega)
          else
            if h_51399610 : b < 51399610 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3961 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3962 b hb (by omega) (by omega)
    else
      if h_51399680 : b < 51399680 then
        if h_51399650 : b < 51399650 then
          if h_51399630 : b < 51399630 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3963 b hb (by omega) (by omega)
          else
            if h_51399640 : b < 51399640 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3964 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3965 b hb (by omega) (by omega)
        else
          if h_51399660 : b < 51399660 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3966 b hb (by omega) (by omega)
          else
            if h_51399670 : b < 51399670 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3967 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3968 b hb (by omega) (by omega)
      else
        if h_51399710 : b < 51399710 then
          if h_51399690 : b < 51399690 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3969 b hb (by omega) (by omega)
          else
            if h_51399700 : b < 51399700 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3970 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3971 b hb (by omega) (by omega)
        else
          if h_51399730 : b < 51399730 then
            if h_51399720 : b < 51399720 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3972 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3973 b hb (by omega) (by omega)
          else
            if h_51399740 : b < 51399740 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3974 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3975 b hb (by omega) (by omega)
  else
    if h_51399870 : b < 51399870 then
      if h_51399810 : b < 51399810 then
        if h_51399780 : b < 51399780 then
          if h_51399760 : b < 51399760 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3976 b hb (by omega) (by omega)
          else
            if h_51399770 : b < 51399770 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3977 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3978 b hb (by omega) (by omega)
        else
          if h_51399790 : b < 51399790 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3979 b hb (by omega) (by omega)
          else
            if h_51399800 : b < 51399800 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3980 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3981 b hb (by omega) (by omega)
      else
        if h_51399840 : b < 51399840 then
          if h_51399820 : b < 51399820 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3982 b hb (by omega) (by omega)
          else
            if h_51399830 : b < 51399830 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3983 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3984 b hb (by omega) (by omega)
        else
          if h_51399850 : b < 51399850 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3985 b hb (by omega) (by omega)
          else
            if h_51399860 : b < 51399860 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3986 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3987 b hb (by omega) (by omega)
    else
      if h_51399930 : b < 51399930 then
        if h_51399900 : b < 51399900 then
          if h_51399880 : b < 51399880 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3988 b hb (by omega) (by omega)
          else
            if h_51399890 : b < 51399890 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3989 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3990 b hb (by omega) (by omega)
        else
          if h_51399910 : b < 51399910 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3991 b hb (by omega) (by omega)
          else
            if h_51399920 : b < 51399920 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3992 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3993 b hb (by omega) (by omega)
      else
        if h_51399960 : b < 51399960 then
          if h_51399940 : b < 51399940 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3994 b hb (by omega) (by omega)
          else
            if h_51399950 : b < 51399950 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3995 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3996 b hb (by omega) (by omega)
        else
          if h_51399980 : b < 51399980 then
            if h_51399970 : b < 51399970 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3997 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3998 b hb (by omega) (by omega)
          else
            if h_51399990 : b < 51399990 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3999 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k4000 b hb (by omega) (by omega)
