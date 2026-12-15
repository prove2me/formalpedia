-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s43
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:06:53.837449+00:00
-- url     : https://prove2.me/submissions/1a438632-f1c3-4783-9ed7-5d75e2e6ab93

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_5a.hex_2b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2101
import Theorems.hex_4a.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2102
import Theorems.hex_76.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2103
import Theorems.hex_18.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2104
import Theorems.hex_a0.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2105
import Theorems.hex_a8.hex_5d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2106
import Theorems.hex_4b.hex_03.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2107
import Theorems.hex_3a.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2108
import Theorems.hex_51.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2109
import Theorems.hex_57.hex_fb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2110
import Theorems.hex_5e.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2111
import Theorems.hex_ff.hex_0a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2112
import Theorems.hex_45.hex_f1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2113
import Theorems.hex_10.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2114
import Theorems.hex_30.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2115
import Theorems.hex_bf.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2116
import Theorems.hex_ac.hex_67.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2117
import Theorems.hex_ae.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2118
import Theorems.hex_2c.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2119
import Theorems.hex_36.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2120
import Theorems.hex_0f.hex_30.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2121
import Theorems.hex_54.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2122
import Theorems.hex_b9.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2123
import Theorems.hex_66.hex_46.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2124
import Theorems.hex_bb.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2125
import Theorems.hex_10.hex_46.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2126
import Theorems.hex_a4.hex_52.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2127
import Theorems.hex_85.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2128
import Theorems.hex_5c.hex_f6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2129
import Theorems.hex_90.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2130
import Theorems.hex_c8.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2131
import Theorems.hex_39.hex_7e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2132
import Theorems.hex_5e.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2133
import Theorems.hex_a2.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2134
import Theorems.hex_d9.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2135
import Theorems.hex_8c.hex_50.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2136
import Theorems.hex_0a.hex_39.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2137
import Theorems.hex_8d.hex_e3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2138
import Theorems.hex_f5.hex_c9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2139
import Theorems.hex_80.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2140
import Theorems.hex_0b.hex_c5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2141
import Theorems.hex_ce.hex_9c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2142
import Theorems.hex_46.hex_ef.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2143
import Theorems.hex_ac.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2144
import Theorems.hex_7a.hex_3d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2145
import Theorems.hex_cc.hex_70.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2146
import Theorems.hex_23.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2147
import Theorems.hex_83.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2148
import Theorems.hex_31.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2149
import Theorems.hex_e0.hex_03.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2150

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51941000 <= b) (hhi : b < 51941500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51941250 : b < 51941250 then
    if h_51941120 : b < 51941120 then
      if h_51941060 : b < 51941060 then
        if h_51941030 : b < 51941030 then
          if h_51941010 : b < 51941010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2101 b hb (by omega) (by omega)
          else
            if h_51941020 : b < 51941020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2102 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2103 b hb (by omega) (by omega)
        else
          if h_51941040 : b < 51941040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2104 b hb (by omega) (by omega)
          else
            if h_51941050 : b < 51941050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2105 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2106 b hb (by omega) (by omega)
      else
        if h_51941090 : b < 51941090 then
          if h_51941070 : b < 51941070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2107 b hb (by omega) (by omega)
          else
            if h_51941080 : b < 51941080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2108 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2109 b hb (by omega) (by omega)
        else
          if h_51941100 : b < 51941100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2110 b hb (by omega) (by omega)
          else
            if h_51941110 : b < 51941110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2111 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2112 b hb (by omega) (by omega)
    else
      if h_51941180 : b < 51941180 then
        if h_51941150 : b < 51941150 then
          if h_51941130 : b < 51941130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2113 b hb (by omega) (by omega)
          else
            if h_51941140 : b < 51941140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2114 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2115 b hb (by omega) (by omega)
        else
          if h_51941160 : b < 51941160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2116 b hb (by omega) (by omega)
          else
            if h_51941170 : b < 51941170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2117 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2118 b hb (by omega) (by omega)
      else
        if h_51941210 : b < 51941210 then
          if h_51941190 : b < 51941190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2119 b hb (by omega) (by omega)
          else
            if h_51941200 : b < 51941200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2120 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2121 b hb (by omega) (by omega)
        else
          if h_51941230 : b < 51941230 then
            if h_51941220 : b < 51941220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2122 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2123 b hb (by omega) (by omega)
          else
            if h_51941240 : b < 51941240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2124 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2125 b hb (by omega) (by omega)
  else
    if h_51941370 : b < 51941370 then
      if h_51941310 : b < 51941310 then
        if h_51941280 : b < 51941280 then
          if h_51941260 : b < 51941260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2126 b hb (by omega) (by omega)
          else
            if h_51941270 : b < 51941270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2127 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2128 b hb (by omega) (by omega)
        else
          if h_51941290 : b < 51941290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2129 b hb (by omega) (by omega)
          else
            if h_51941300 : b < 51941300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2130 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2131 b hb (by omega) (by omega)
      else
        if h_51941340 : b < 51941340 then
          if h_51941320 : b < 51941320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2132 b hb (by omega) (by omega)
          else
            if h_51941330 : b < 51941330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2133 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2134 b hb (by omega) (by omega)
        else
          if h_51941350 : b < 51941350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2135 b hb (by omega) (by omega)
          else
            if h_51941360 : b < 51941360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2136 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2137 b hb (by omega) (by omega)
    else
      if h_51941430 : b < 51941430 then
        if h_51941400 : b < 51941400 then
          if h_51941380 : b < 51941380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2138 b hb (by omega) (by omega)
          else
            if h_51941390 : b < 51941390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2139 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2140 b hb (by omega) (by omega)
        else
          if h_51941410 : b < 51941410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2141 b hb (by omega) (by omega)
          else
            if h_51941420 : b < 51941420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2142 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2143 b hb (by omega) (by omega)
      else
        if h_51941460 : b < 51941460 then
          if h_51941440 : b < 51941440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2144 b hb (by omega) (by omega)
          else
            if h_51941450 : b < 51941450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2145 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2146 b hb (by omega) (by omega)
        else
          if h_51941480 : b < 51941480 then
            if h_51941470 : b < 51941470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2147 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2148 b hb (by omega) (by omega)
          else
            if h_51941490 : b < 51941490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2149 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2150 b hb (by omega) (by omega)
