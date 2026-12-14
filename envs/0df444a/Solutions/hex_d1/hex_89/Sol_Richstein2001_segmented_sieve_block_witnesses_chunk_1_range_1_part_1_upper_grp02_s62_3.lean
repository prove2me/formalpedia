-- Prove2me | solution 3 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_s62
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T15:54:02.137818+00:00
-- url     : https://prove2.me/submissions/100fb949-8ed3-4c7e-bf20-42a950d141db

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_86.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3051
import Theorems.hex_ee.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3052
import Theorems.hex_a3.hex_c0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3053
import Theorems.hex_f5.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3054
import Theorems.hex_e8.hex_2c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3055
import Theorems.hex_ae.hex_ad.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3056
import Theorems.hex_e3.hex_22.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3057
import Theorems.hex_52.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3058
import Theorems.hex_9f.hex_ea.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3059
import Theorems.hex_78.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3060
import Theorems.hex_9b.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3061
import Theorems.hex_bb.hex_43.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3062
import Theorems.hex_37.hex_26.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3063
import Theorems.hex_aa.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3064
import Theorems.hex_6b.hex_0e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3065
import Theorems.hex_e0.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3066
import Theorems.hex_b9.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3067
import Theorems.hex_c5.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3068
import Theorems.hex_76.hex_a7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3069
import Theorems.hex_f0.hex_67.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3070
import Theorems.hex_a9.hex_e3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3071
import Theorems.hex_d3.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3072
import Theorems.hex_3f.hex_5e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3073
import Theorems.hex_da.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3074
import Theorems.hex_f2.hex_e5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3075
import Theorems.hex_5c.hex_e3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3076
import Theorems.hex_5c.hex_34.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3077
import Theorems.hex_89.hex_18.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3078
import Theorems.hex_64.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3079
import Theorems.hex_88.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3080
import Theorems.hex_cc.hex_07.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3081
import Theorems.hex_ac.hex_c9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3082
import Theorems.hex_2a.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3083
import Theorems.hex_1e.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3084
import Theorems.hex_66.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3085
import Theorems.hex_2d.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3086
import Theorems.hex_9b.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3087
import Theorems.hex_90.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3088
import Theorems.hex_79.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3089
import Theorems.hex_c8.hex_3e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3090
import Theorems.hex_d6.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3091
import Theorems.hex_fc.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3092
import Theorems.hex_61.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3093
import Theorems.hex_4f.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3094
import Theorems.hex_2f.hex_b3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3095
import Theorems.hex_70.hex_17.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3096
import Theorems.hex_77.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3097
import Theorems.hex_62.hex_a4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3098
import Theorems.hex_6e.hex_f8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3099
import Theorems.hex_c0.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3100

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50090000 <= b) (hhi : b < 50090500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_50090250 : b < 50090250 then
    if h_50090120 : b < 50090120 then
      if h_50090060 : b < 50090060 then
        if h_50090030 : b < 50090030 then
          if h_50090010 : b < 50090010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3051 b hb (by omega) (by omega)
          else
            if h_50090020 : b < 50090020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3052 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3053 b hb (by omega) (by omega)
        else
          if h_50090040 : b < 50090040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3054 b hb (by omega) (by omega)
          else
            if h_50090050 : b < 50090050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3055 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3056 b hb (by omega) (by omega)
      else
        if h_50090090 : b < 50090090 then
          if h_50090070 : b < 50090070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3057 b hb (by omega) (by omega)
          else
            if h_50090080 : b < 50090080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3058 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3059 b hb (by omega) (by omega)
        else
          if h_50090100 : b < 50090100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3060 b hb (by omega) (by omega)
          else
            if h_50090110 : b < 50090110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3061 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3062 b hb (by omega) (by omega)
    else
      if h_50090180 : b < 50090180 then
        if h_50090150 : b < 50090150 then
          if h_50090130 : b < 50090130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3063 b hb (by omega) (by omega)
          else
            if h_50090140 : b < 50090140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3064 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3065 b hb (by omega) (by omega)
        else
          if h_50090160 : b < 50090160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3066 b hb (by omega) (by omega)
          else
            if h_50090170 : b < 50090170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3067 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3068 b hb (by omega) (by omega)
      else
        if h_50090210 : b < 50090210 then
          if h_50090190 : b < 50090190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3069 b hb (by omega) (by omega)
          else
            if h_50090200 : b < 50090200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3070 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3071 b hb (by omega) (by omega)
        else
          if h_50090230 : b < 50090230 then
            if h_50090220 : b < 50090220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3072 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3073 b hb (by omega) (by omega)
          else
            if h_50090240 : b < 50090240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3074 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3075 b hb (by omega) (by omega)
  else
    if h_50090370 : b < 50090370 then
      if h_50090310 : b < 50090310 then
        if h_50090280 : b < 50090280 then
          if h_50090260 : b < 50090260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3076 b hb (by omega) (by omega)
          else
            if h_50090270 : b < 50090270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3077 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3078 b hb (by omega) (by omega)
        else
          if h_50090290 : b < 50090290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3079 b hb (by omega) (by omega)
          else
            if h_50090300 : b < 50090300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3080 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3081 b hb (by omega) (by omega)
      else
        if h_50090340 : b < 50090340 then
          if h_50090320 : b < 50090320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3082 b hb (by omega) (by omega)
          else
            if h_50090330 : b < 50090330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3083 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3084 b hb (by omega) (by omega)
        else
          if h_50090350 : b < 50090350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3085 b hb (by omega) (by omega)
          else
            if h_50090360 : b < 50090360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3086 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3087 b hb (by omega) (by omega)
    else
      if h_50090430 : b < 50090430 then
        if h_50090400 : b < 50090400 then
          if h_50090380 : b < 50090380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3088 b hb (by omega) (by omega)
          else
            if h_50090390 : b < 50090390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3089 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3090 b hb (by omega) (by omega)
        else
          if h_50090410 : b < 50090410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3091 b hb (by omega) (by omega)
          else
            if h_50090420 : b < 50090420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3092 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3093 b hb (by omega) (by omega)
      else
        if h_50090460 : b < 50090460 then
          if h_50090440 : b < 50090440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3094 b hb (by omega) (by omega)
          else
            if h_50090450 : b < 50090450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3095 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3096 b hb (by omega) (by omega)
        else
          if h_50090480 : b < 50090480 then
            if h_50090470 : b < 50090470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3097 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3098 b hb (by omega) (by omega)
          else
            if h_50090490 : b < 50090490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3099 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3100 b hb (by omega) (by omega)
