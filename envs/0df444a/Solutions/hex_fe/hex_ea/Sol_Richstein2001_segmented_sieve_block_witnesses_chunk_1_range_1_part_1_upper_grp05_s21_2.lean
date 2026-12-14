-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_s21
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T16:04:15.38485+00:00
-- url     : https://prove2.me/submissions/b0722d3c-2380-4d9f-a511-2b798fa07a02

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_73.hex_50.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1001
import Theorems.hex_aa.hex_49.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1002
import Theorems.hex_75.hex_66.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1003
import Theorems.hex_2d.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1004
import Theorems.hex_f6.hex_9f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1005
import Theorems.hex_90.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1006
import Theorems.hex_cb.hex_08.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1007
import Theorems.hex_5b.hex_76.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1008
import Theorems.hex_69.hex_fc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1009
import Theorems.hex_ff.hex_49.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1010
import Theorems.hex_91.hex_c4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1011
import Theorems.hex_7e.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1012
import Theorems.hex_4f.hex_ff.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1013
import Theorems.hex_b6.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1014
import Theorems.hex_28.hex_11.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1015
import Theorems.hex_75.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1016
import Theorems.hex_83.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1017
import Theorems.hex_95.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1018
import Theorems.hex_00.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1019
import Theorems.hex_37.hex_ff.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1020
import Theorems.hex_a5.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1021
import Theorems.hex_a0.hex_95.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1022
import Theorems.hex_03.hex_c4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1023
import Theorems.hex_24.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1024
import Theorems.hex_f3.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1025
import Theorems.hex_69.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1026
import Theorems.hex_ef.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1027
import Theorems.hex_54.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1028
import Theorems.hex_07.hex_7c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1029
import Theorems.hex_ad.hex_f3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1030
import Theorems.hex_0e.hex_5e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1031
import Theorems.hex_df.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1032
import Theorems.hex_7d.hex_b3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1033
import Theorems.hex_93.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1034
import Theorems.hex_cc.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1035
import Theorems.hex_05.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1036
import Theorems.hex_21.hex_46.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1037
import Theorems.hex_11.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1038
import Theorems.hex_9a.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1039
import Theorems.hex_5d.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1040
import Theorems.hex_ac.hex_18.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1041
import Theorems.hex_8a.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1042
import Theorems.hex_09.hex_22.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1043
import Theorems.hex_3a.hex_1b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1044
import Theorems.hex_c1.hex_da.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1045
import Theorems.hex_8f.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1046
import Theorems.hex_81.hex_03.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1047
import Theorems.hex_26.hex_4d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1048
import Theorems.hex_a2.hex_3b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1049
import Theorems.hex_49.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1050

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50218000 <= b) (hhi : b < 50218500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_50218250 : b < 50218250 then
    if h_50218120 : b < 50218120 then
      if h_50218060 : b < 50218060 then
        if h_50218030 : b < 50218030 then
          if h_50218010 : b < 50218010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1001 b hb (by omega) (by omega)
          else
            if h_50218020 : b < 50218020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1002 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1003 b hb (by omega) (by omega)
        else
          if h_50218040 : b < 50218040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1004 b hb (by omega) (by omega)
          else
            if h_50218050 : b < 50218050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1005 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1006 b hb (by omega) (by omega)
      else
        if h_50218090 : b < 50218090 then
          if h_50218070 : b < 50218070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1007 b hb (by omega) (by omega)
          else
            if h_50218080 : b < 50218080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1008 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1009 b hb (by omega) (by omega)
        else
          if h_50218100 : b < 50218100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1010 b hb (by omega) (by omega)
          else
            if h_50218110 : b < 50218110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1011 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1012 b hb (by omega) (by omega)
    else
      if h_50218180 : b < 50218180 then
        if h_50218150 : b < 50218150 then
          if h_50218130 : b < 50218130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1013 b hb (by omega) (by omega)
          else
            if h_50218140 : b < 50218140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1014 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1015 b hb (by omega) (by omega)
        else
          if h_50218160 : b < 50218160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1016 b hb (by omega) (by omega)
          else
            if h_50218170 : b < 50218170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1017 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1018 b hb (by omega) (by omega)
      else
        if h_50218210 : b < 50218210 then
          if h_50218190 : b < 50218190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1019 b hb (by omega) (by omega)
          else
            if h_50218200 : b < 50218200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1020 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1021 b hb (by omega) (by omega)
        else
          if h_50218230 : b < 50218230 then
            if h_50218220 : b < 50218220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1022 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1023 b hb (by omega) (by omega)
          else
            if h_50218240 : b < 50218240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1024 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1025 b hb (by omega) (by omega)
  else
    if h_50218370 : b < 50218370 then
      if h_50218310 : b < 50218310 then
        if h_50218280 : b < 50218280 then
          if h_50218260 : b < 50218260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1026 b hb (by omega) (by omega)
          else
            if h_50218270 : b < 50218270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1027 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1028 b hb (by omega) (by omega)
        else
          if h_50218290 : b < 50218290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1029 b hb (by omega) (by omega)
          else
            if h_50218300 : b < 50218300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1030 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1031 b hb (by omega) (by omega)
      else
        if h_50218340 : b < 50218340 then
          if h_50218320 : b < 50218320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1032 b hb (by omega) (by omega)
          else
            if h_50218330 : b < 50218330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1033 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1034 b hb (by omega) (by omega)
        else
          if h_50218350 : b < 50218350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1035 b hb (by omega) (by omega)
          else
            if h_50218360 : b < 50218360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1036 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1037 b hb (by omega) (by omega)
    else
      if h_50218430 : b < 50218430 then
        if h_50218400 : b < 50218400 then
          if h_50218380 : b < 50218380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1038 b hb (by omega) (by omega)
          else
            if h_50218390 : b < 50218390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1039 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1040 b hb (by omega) (by omega)
        else
          if h_50218410 : b < 50218410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1041 b hb (by omega) (by omega)
          else
            if h_50218420 : b < 50218420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1042 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1043 b hb (by omega) (by omega)
      else
        if h_50218460 : b < 50218460 then
          if h_50218440 : b < 50218440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1044 b hb (by omega) (by omega)
          else
            if h_50218450 : b < 50218450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1045 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1046 b hb (by omega) (by omega)
        else
          if h_50218480 : b < 50218480 then
            if h_50218470 : b < 50218470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1047 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1048 b hb (by omega) (by omega)
          else
            if h_50218490 : b < 50218490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1049 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1050 b hb (by omega) (by omega)
