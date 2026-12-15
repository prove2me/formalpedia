-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_s59
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T04:33:55.160679+00:00
-- url     : https://prove2.me/submissions/c5d4d1cd-86e0-4bcb-adde-f9ef4b76be4c

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_3a.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2901
import Theorems.hex_6c.hex_46.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2902
import Theorems.hex_76.hex_56.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2903
import Theorems.hex_37.hex_c4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2904
import Theorems.hex_71.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2905
import Theorems.hex_97.hex_42.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2906
import Theorems.hex_c8.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2907
import Theorems.hex_f7.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2908
import Theorems.hex_90.hex_1b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2909
import Theorems.hex_cc.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2910
import Theorems.hex_1c.hex_54.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2911
import Theorems.hex_e9.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2912
import Theorems.hex_ca.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2913
import Theorems.hex_69.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2914
import Theorems.hex_fe.hex_58.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2915
import Theorems.hex_6e.hex_50.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2916
import Theorems.hex_53.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2917
import Theorems.hex_22.hex_e6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2918
import Theorems.hex_6c.hex_ff.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2919
import Theorems.hex_e3.hex_5e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2920
import Theorems.hex_d0.hex_42.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2921
import Theorems.hex_47.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2922
import Theorems.hex_51.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2923
import Theorems.hex_6e.hex_a4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2924
import Theorems.hex_4d.hex_5f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2925
import Theorems.hex_d3.hex_07.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2926
import Theorems.hex_7f.hex_38.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2927
import Theorems.hex_de.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2928
import Theorems.hex_fe.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2929
import Theorems.hex_75.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2930
import Theorems.hex_d1.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2931
import Theorems.hex_c2.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2932
import Theorems.hex_b4.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2933
import Theorems.hex_f9.hex_7c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2934
import Theorems.hex_e2.hex_fc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2935
import Theorems.hex_b9.hex_2c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2936
import Theorems.hex_af.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2937
import Theorems.hex_5a.hex_9c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2938
import Theorems.hex_2b.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2939
import Theorems.hex_5e.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2940
import Theorems.hex_7e.hex_e5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2941
import Theorems.hex_fb.hex_91.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2942
import Theorems.hex_e2.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2943
import Theorems.hex_28.hex_d6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2944
import Theorems.hex_5f.hex_f7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2945
import Theorems.hex_87.hex_0e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2946
import Theorems.hex_bb.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2947
import Theorems.hex_85.hex_bb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2948
import Theorems.hex_4b.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2949
import Theorems.hex_fc.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2950

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50732000 <= b) (hhi : b < 50732500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_50732250 : b < 50732250 then
    if h_50732120 : b < 50732120 then
      if h_50732060 : b < 50732060 then
        if h_50732030 : b < 50732030 then
          if h_50732010 : b < 50732010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2901 b hb (by omega) (by omega)
          else
            if h_50732020 : b < 50732020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2902 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2903 b hb (by omega) (by omega)
        else
          if h_50732040 : b < 50732040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2904 b hb (by omega) (by omega)
          else
            if h_50732050 : b < 50732050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2905 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2906 b hb (by omega) (by omega)
      else
        if h_50732090 : b < 50732090 then
          if h_50732070 : b < 50732070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2907 b hb (by omega) (by omega)
          else
            if h_50732080 : b < 50732080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2908 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2909 b hb (by omega) (by omega)
        else
          if h_50732100 : b < 50732100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2910 b hb (by omega) (by omega)
          else
            if h_50732110 : b < 50732110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2911 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2912 b hb (by omega) (by omega)
    else
      if h_50732180 : b < 50732180 then
        if h_50732150 : b < 50732150 then
          if h_50732130 : b < 50732130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2913 b hb (by omega) (by omega)
          else
            if h_50732140 : b < 50732140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2914 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2915 b hb (by omega) (by omega)
        else
          if h_50732160 : b < 50732160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2916 b hb (by omega) (by omega)
          else
            if h_50732170 : b < 50732170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2917 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2918 b hb (by omega) (by omega)
      else
        if h_50732210 : b < 50732210 then
          if h_50732190 : b < 50732190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2919 b hb (by omega) (by omega)
          else
            if h_50732200 : b < 50732200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2920 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2921 b hb (by omega) (by omega)
        else
          if h_50732230 : b < 50732230 then
            if h_50732220 : b < 50732220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2922 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2923 b hb (by omega) (by omega)
          else
            if h_50732240 : b < 50732240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2924 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2925 b hb (by omega) (by omega)
  else
    if h_50732370 : b < 50732370 then
      if h_50732310 : b < 50732310 then
        if h_50732280 : b < 50732280 then
          if h_50732260 : b < 50732260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2926 b hb (by omega) (by omega)
          else
            if h_50732270 : b < 50732270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2927 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2928 b hb (by omega) (by omega)
        else
          if h_50732290 : b < 50732290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2929 b hb (by omega) (by omega)
          else
            if h_50732300 : b < 50732300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2930 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2931 b hb (by omega) (by omega)
      else
        if h_50732340 : b < 50732340 then
          if h_50732320 : b < 50732320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2932 b hb (by omega) (by omega)
          else
            if h_50732330 : b < 50732330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2933 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2934 b hb (by omega) (by omega)
        else
          if h_50732350 : b < 50732350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2935 b hb (by omega) (by omega)
          else
            if h_50732360 : b < 50732360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2936 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2937 b hb (by omega) (by omega)
    else
      if h_50732430 : b < 50732430 then
        if h_50732400 : b < 50732400 then
          if h_50732380 : b < 50732380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2938 b hb (by omega) (by omega)
          else
            if h_50732390 : b < 50732390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2939 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2940 b hb (by omega) (by omega)
        else
          if h_50732410 : b < 50732410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2941 b hb (by omega) (by omega)
          else
            if h_50732420 : b < 50732420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2942 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2943 b hb (by omega) (by omega)
      else
        if h_50732460 : b < 50732460 then
          if h_50732440 : b < 50732440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2944 b hb (by omega) (by omega)
          else
            if h_50732450 : b < 50732450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2945 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2946 b hb (by omega) (by omega)
        else
          if h_50732480 : b < 50732480 then
            if h_50732470 : b < 50732470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2947 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2948 b hb (by omega) (by omega)
          else
            if h_50732490 : b < 50732490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2949 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k2950 b hb (by omega) (by omega)
