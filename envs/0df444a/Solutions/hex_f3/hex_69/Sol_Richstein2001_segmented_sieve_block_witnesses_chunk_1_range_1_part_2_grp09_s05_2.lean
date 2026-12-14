-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_s05
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T16:13:49.372169+00:00
-- url     : https://prove2.me/submissions/e743039d-a8d0-4094-94ef-55e84de64a57

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_39.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0201
import Theorems.hex_6d.hex_22.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0202
import Theorems.hex_9d.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0203
import Theorems.hex_b9.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0204
import Theorems.hex_4a.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0205
import Theorems.hex_07.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0206
import Theorems.hex_4e.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0207
import Theorems.hex_e7.hex_07.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0208
import Theorems.hex_54.hex_03.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0209
import Theorems.hex_4f.hex_04.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0210
import Theorems.hex_ac.hex_f6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0211
import Theorems.hex_af.hex_7e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0212
import Theorems.hex_e1.hex_90.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0213
import Theorems.hex_c1.hex_05.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0214
import Theorems.hex_1e.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0215
import Theorems.hex_69.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0216
import Theorems.hex_b0.hex_90.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0217
import Theorems.hex_02.hex_2c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0218
import Theorems.hex_7c.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0219
import Theorems.hex_2e.hex_14.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0220
import Theorems.hex_8a.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0221
import Theorems.hex_2e.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0222
import Theorems.hex_c7.hex_18.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0223
import Theorems.hex_87.hex_0a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0224
import Theorems.hex_b8.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0225
import Theorems.hex_72.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0226
import Theorems.hex_d6.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0227
import Theorems.hex_ee.hex_ab.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0228
import Theorems.hex_4c.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0229
import Theorems.hex_37.hex_f9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0230
import Theorems.hex_78.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0231
import Theorems.hex_73.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0232
import Theorems.hex_d5.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0233
import Theorems.hex_b6.hex_38.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0234
import Theorems.hex_e0.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0235
import Theorems.hex_83.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0236
import Theorems.hex_fe.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0237
import Theorems.hex_4a.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0238
import Theorems.hex_7e.hex_c6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0239
import Theorems.hex_04.hex_46.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0240
import Theorems.hex_cc.hex_70.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0241
import Theorems.hex_55.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0242
import Theorems.hex_85.hex_e5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0243
import Theorems.hex_eb.hex_ef.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0244
import Theorems.hex_dd.hex_33.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0245
import Theorems.hex_8a.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0246
import Theorems.hex_9b.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0247
import Theorems.hex_e4.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0248
import Theorems.hex_d7.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0249
import Theorems.hex_51.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0250

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51322000 <= b) (hhi : b < 51322500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51322250 : b < 51322250 then
    if h_51322120 : b < 51322120 then
      if h_51322060 : b < 51322060 then
        if h_51322030 : b < 51322030 then
          if h_51322010 : b < 51322010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0201 b hb (by omega) (by omega)
          else
            if h_51322020 : b < 51322020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0202 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0203 b hb (by omega) (by omega)
        else
          if h_51322040 : b < 51322040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0204 b hb (by omega) (by omega)
          else
            if h_51322050 : b < 51322050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0205 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0206 b hb (by omega) (by omega)
      else
        if h_51322090 : b < 51322090 then
          if h_51322070 : b < 51322070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0207 b hb (by omega) (by omega)
          else
            if h_51322080 : b < 51322080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0208 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0209 b hb (by omega) (by omega)
        else
          if h_51322100 : b < 51322100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0210 b hb (by omega) (by omega)
          else
            if h_51322110 : b < 51322110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0211 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0212 b hb (by omega) (by omega)
    else
      if h_51322180 : b < 51322180 then
        if h_51322150 : b < 51322150 then
          if h_51322130 : b < 51322130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0213 b hb (by omega) (by omega)
          else
            if h_51322140 : b < 51322140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0214 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0215 b hb (by omega) (by omega)
        else
          if h_51322160 : b < 51322160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0216 b hb (by omega) (by omega)
          else
            if h_51322170 : b < 51322170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0217 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0218 b hb (by omega) (by omega)
      else
        if h_51322210 : b < 51322210 then
          if h_51322190 : b < 51322190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0219 b hb (by omega) (by omega)
          else
            if h_51322200 : b < 51322200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0220 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0221 b hb (by omega) (by omega)
        else
          if h_51322230 : b < 51322230 then
            if h_51322220 : b < 51322220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0222 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0223 b hb (by omega) (by omega)
          else
            if h_51322240 : b < 51322240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0224 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0225 b hb (by omega) (by omega)
  else
    if h_51322370 : b < 51322370 then
      if h_51322310 : b < 51322310 then
        if h_51322280 : b < 51322280 then
          if h_51322260 : b < 51322260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0226 b hb (by omega) (by omega)
          else
            if h_51322270 : b < 51322270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0227 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0228 b hb (by omega) (by omega)
        else
          if h_51322290 : b < 51322290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0229 b hb (by omega) (by omega)
          else
            if h_51322300 : b < 51322300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0230 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0231 b hb (by omega) (by omega)
      else
        if h_51322340 : b < 51322340 then
          if h_51322320 : b < 51322320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0232 b hb (by omega) (by omega)
          else
            if h_51322330 : b < 51322330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0233 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0234 b hb (by omega) (by omega)
        else
          if h_51322350 : b < 51322350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0235 b hb (by omega) (by omega)
          else
            if h_51322360 : b < 51322360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0236 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0237 b hb (by omega) (by omega)
    else
      if h_51322430 : b < 51322430 then
        if h_51322400 : b < 51322400 then
          if h_51322380 : b < 51322380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0238 b hb (by omega) (by omega)
          else
            if h_51322390 : b < 51322390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0239 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0240 b hb (by omega) (by omega)
        else
          if h_51322410 : b < 51322410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0241 b hb (by omega) (by omega)
          else
            if h_51322420 : b < 51322420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0242 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0243 b hb (by omega) (by omega)
      else
        if h_51322460 : b < 51322460 then
          if h_51322440 : b < 51322440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0244 b hb (by omega) (by omega)
          else
            if h_51322450 : b < 51322450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0245 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0246 b hb (by omega) (by omega)
        else
          if h_51322480 : b < 51322480 then
            if h_51322470 : b < 51322470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0247 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0248 b hb (by omega) (by omega)
          else
            if h_51322490 : b < 51322490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0249 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k0250 b hb (by omega) (by omega)
