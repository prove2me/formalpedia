-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_s45
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T04:49:10.82454+00:00
-- url     : https://prove2.me/submissions/41a6bfc3-55d0-4860-b105-1d96be88cfd0

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_1e.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2201
import Theorems.hex_a6.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2202
import Theorems.hex_b3.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2203
import Theorems.hex_a7.hex_cd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2204
import Theorems.hex_cf.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2205
import Theorems.hex_2f.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2206
import Theorems.hex_44.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2207
import Theorems.hex_6f.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2208
import Theorems.hex_ca.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2209
import Theorems.hex_73.hex_9c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2210
import Theorems.hex_eb.hex_57.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2211
import Theorems.hex_a8.hex_00.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2212
import Theorems.hex_1b.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2213
import Theorems.hex_37.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2214
import Theorems.hex_3a.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2215
import Theorems.hex_e7.hex_f1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2216
import Theorems.hex_fc.hex_0b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2217
import Theorems.hex_8f.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2218
import Theorems.hex_4c.hex_3b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2219
import Theorems.hex_99.hex_5d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2220
import Theorems.hex_45.hex_41.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2221
import Theorems.hex_0e.hex_21.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2222
import Theorems.hex_85.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2223
import Theorems.hex_9a.hex_5f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2224
import Theorems.hex_7c.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2225
import Theorems.hex_8e.hex_b2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2226
import Theorems.hex_6c.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2227
import Theorems.hex_a1.hex_00.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2228
import Theorems.hex_57.hex_ff.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2229
import Theorems.hex_82.hex_56.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2230
import Theorems.hex_5c.hex_b1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2231
import Theorems.hex_ed.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2232
import Theorems.hex_cc.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2233
import Theorems.hex_27.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2234
import Theorems.hex_a6.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2235
import Theorems.hex_ba.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2236
import Theorems.hex_b3.hex_c2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2237
import Theorems.hex_9a.hex_a4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2238
import Theorems.hex_8d.hex_a4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2239
import Theorems.hex_78.hex_88.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2240
import Theorems.hex_5f.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2241
import Theorems.hex_45.hex_47.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2242
import Theorems.hex_cb.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2243
import Theorems.hex_6e.hex_9f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2244
import Theorems.hex_93.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2245
import Theorems.hex_8a.hex_43.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2246
import Theorems.hex_99.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2247
import Theorems.hex_86.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2248
import Theorems.hex_0b.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2249
import Theorems.hex_14.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2250

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51702000 <= b) (hhi : b < 51702500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51702250 : b < 51702250 then
    if h_51702120 : b < 51702120 then
      if h_51702060 : b < 51702060 then
        if h_51702030 : b < 51702030 then
          if h_51702010 : b < 51702010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2201 b hb (by omega) (by omega)
          else
            if h_51702020 : b < 51702020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2202 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2203 b hb (by omega) (by omega)
        else
          if h_51702040 : b < 51702040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2204 b hb (by omega) (by omega)
          else
            if h_51702050 : b < 51702050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2205 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2206 b hb (by omega) (by omega)
      else
        if h_51702090 : b < 51702090 then
          if h_51702070 : b < 51702070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2207 b hb (by omega) (by omega)
          else
            if h_51702080 : b < 51702080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2208 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2209 b hb (by omega) (by omega)
        else
          if h_51702100 : b < 51702100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2210 b hb (by omega) (by omega)
          else
            if h_51702110 : b < 51702110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2211 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2212 b hb (by omega) (by omega)
    else
      if h_51702180 : b < 51702180 then
        if h_51702150 : b < 51702150 then
          if h_51702130 : b < 51702130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2213 b hb (by omega) (by omega)
          else
            if h_51702140 : b < 51702140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2214 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2215 b hb (by omega) (by omega)
        else
          if h_51702160 : b < 51702160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2216 b hb (by omega) (by omega)
          else
            if h_51702170 : b < 51702170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2217 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2218 b hb (by omega) (by omega)
      else
        if h_51702210 : b < 51702210 then
          if h_51702190 : b < 51702190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2219 b hb (by omega) (by omega)
          else
            if h_51702200 : b < 51702200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2220 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2221 b hb (by omega) (by omega)
        else
          if h_51702230 : b < 51702230 then
            if h_51702220 : b < 51702220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2222 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2223 b hb (by omega) (by omega)
          else
            if h_51702240 : b < 51702240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2224 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2225 b hb (by omega) (by omega)
  else
    if h_51702370 : b < 51702370 then
      if h_51702310 : b < 51702310 then
        if h_51702280 : b < 51702280 then
          if h_51702260 : b < 51702260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2226 b hb (by omega) (by omega)
          else
            if h_51702270 : b < 51702270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2227 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2228 b hb (by omega) (by omega)
        else
          if h_51702290 : b < 51702290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2229 b hb (by omega) (by omega)
          else
            if h_51702300 : b < 51702300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2230 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2231 b hb (by omega) (by omega)
      else
        if h_51702340 : b < 51702340 then
          if h_51702320 : b < 51702320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2232 b hb (by omega) (by omega)
          else
            if h_51702330 : b < 51702330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2233 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2234 b hb (by omega) (by omega)
        else
          if h_51702350 : b < 51702350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2235 b hb (by omega) (by omega)
          else
            if h_51702360 : b < 51702360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2236 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2237 b hb (by omega) (by omega)
    else
      if h_51702430 : b < 51702430 then
        if h_51702400 : b < 51702400 then
          if h_51702380 : b < 51702380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2238 b hb (by omega) (by omega)
          else
            if h_51702390 : b < 51702390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2239 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2240 b hb (by omega) (by omega)
        else
          if h_51702410 : b < 51702410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2241 b hb (by omega) (by omega)
          else
            if h_51702420 : b < 51702420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2242 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2243 b hb (by omega) (by omega)
      else
        if h_51702460 : b < 51702460 then
          if h_51702440 : b < 51702440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2244 b hb (by omega) (by omega)
          else
            if h_51702450 : b < 51702450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2245 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2246 b hb (by omega) (by omega)
        else
          if h_51702480 : b < 51702480 then
            if h_51702470 : b < 51702470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2247 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2248 b hb (by omega) (by omega)
          else
            if h_51702490 : b < 51702490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2249 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k2250 b hb (by omega) (by omega)
