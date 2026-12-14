-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_s05
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T16:28:44.965806+00:00
-- url     : https://prove2.me/submissions/a5ab1f52-ff8f-44e4-9631-36b82d86fd5c

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_49.hex_4c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0201
import Theorems.hex_5b.hex_a6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0202
import Theorems.hex_46.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0203
import Theorems.hex_f6.hex_d6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0204
import Theorems.hex_0c.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0205
import Theorems.hex_51.hex_f7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0206
import Theorems.hex_e8.hex_f9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0207
import Theorems.hex_44.hex_f3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0208
import Theorems.hex_fe.hex_e3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0209
import Theorems.hex_5d.hex_a7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0210
import Theorems.hex_1a.hex_0b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0211
import Theorems.hex_4f.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0212
import Theorems.hex_bf.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0213
import Theorems.hex_0c.hex_48.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0214
import Theorems.hex_28.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0215
import Theorems.hex_e1.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0216
import Theorems.hex_05.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0217
import Theorems.hex_b0.hex_bb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0218
import Theorems.hex_24.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0219
import Theorems.hex_ba.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0220
import Theorems.hex_1b.hex_7c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0221
import Theorems.hex_12.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0222
import Theorems.hex_a8.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0223
import Theorems.hex_76.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0224
import Theorems.hex_ac.hex_c3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0225
import Theorems.hex_a5.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0226
import Theorems.hex_d3.hex_78.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0227
import Theorems.hex_49.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0228
import Theorems.hex_d9.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0229
import Theorems.hex_de.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0230
import Theorems.hex_26.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0231
import Theorems.hex_36.hex_3f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0232
import Theorems.hex_17.hex_34.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0233
import Theorems.hex_c1.hex_a7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0234
import Theorems.hex_17.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0235
import Theorems.hex_7a.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0236
import Theorems.hex_e4.hex_88.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0237
import Theorems.hex_d7.hex_ea.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0238
import Theorems.hex_08.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0239
import Theorems.hex_26.hex_05.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0240
import Theorems.hex_f7.hex_ff.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0241
import Theorems.hex_53.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0242
import Theorems.hex_67.hex_7c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0243
import Theorems.hex_3b.hex_3e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0244
import Theorems.hex_ad.hex_9d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0245
import Theorems.hex_ea.hex_ee.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0246
import Theorems.hex_4d.hex_f6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0247
import Theorems.hex_fd.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0248
import Theorems.hex_a5.hex_90.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0249
import Theorems.hex_84.hex_66.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0250

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50655500 <= b) (hhi : b < 50656000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_50655750 : b < 50655750 then
    if h_50655620 : b < 50655620 then
      if h_50655560 : b < 50655560 then
        if h_50655530 : b < 50655530 then
          if h_50655510 : b < 50655510 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0201 b hb (by omega) (by omega)
          else
            if h_50655520 : b < 50655520 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0202 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0203 b hb (by omega) (by omega)
        else
          if h_50655540 : b < 50655540 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0204 b hb (by omega) (by omega)
          else
            if h_50655550 : b < 50655550 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0205 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0206 b hb (by omega) (by omega)
      else
        if h_50655590 : b < 50655590 then
          if h_50655570 : b < 50655570 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0207 b hb (by omega) (by omega)
          else
            if h_50655580 : b < 50655580 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0208 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0209 b hb (by omega) (by omega)
        else
          if h_50655600 : b < 50655600 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0210 b hb (by omega) (by omega)
          else
            if h_50655610 : b < 50655610 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0211 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0212 b hb (by omega) (by omega)
    else
      if h_50655680 : b < 50655680 then
        if h_50655650 : b < 50655650 then
          if h_50655630 : b < 50655630 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0213 b hb (by omega) (by omega)
          else
            if h_50655640 : b < 50655640 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0214 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0215 b hb (by omega) (by omega)
        else
          if h_50655660 : b < 50655660 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0216 b hb (by omega) (by omega)
          else
            if h_50655670 : b < 50655670 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0217 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0218 b hb (by omega) (by omega)
      else
        if h_50655710 : b < 50655710 then
          if h_50655690 : b < 50655690 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0219 b hb (by omega) (by omega)
          else
            if h_50655700 : b < 50655700 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0220 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0221 b hb (by omega) (by omega)
        else
          if h_50655730 : b < 50655730 then
            if h_50655720 : b < 50655720 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0222 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0223 b hb (by omega) (by omega)
          else
            if h_50655740 : b < 50655740 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0224 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0225 b hb (by omega) (by omega)
  else
    if h_50655870 : b < 50655870 then
      if h_50655810 : b < 50655810 then
        if h_50655780 : b < 50655780 then
          if h_50655760 : b < 50655760 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0226 b hb (by omega) (by omega)
          else
            if h_50655770 : b < 50655770 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0227 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0228 b hb (by omega) (by omega)
        else
          if h_50655790 : b < 50655790 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0229 b hb (by omega) (by omega)
          else
            if h_50655800 : b < 50655800 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0230 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0231 b hb (by omega) (by omega)
      else
        if h_50655840 : b < 50655840 then
          if h_50655820 : b < 50655820 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0232 b hb (by omega) (by omega)
          else
            if h_50655830 : b < 50655830 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0233 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0234 b hb (by omega) (by omega)
        else
          if h_50655850 : b < 50655850 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0235 b hb (by omega) (by omega)
          else
            if h_50655860 : b < 50655860 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0236 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0237 b hb (by omega) (by omega)
    else
      if h_50655930 : b < 50655930 then
        if h_50655900 : b < 50655900 then
          if h_50655880 : b < 50655880 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0238 b hb (by omega) (by omega)
          else
            if h_50655890 : b < 50655890 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0239 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0240 b hb (by omega) (by omega)
        else
          if h_50655910 : b < 50655910 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0241 b hb (by omega) (by omega)
          else
            if h_50655920 : b < 50655920 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0242 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0243 b hb (by omega) (by omega)
      else
        if h_50655960 : b < 50655960 then
          if h_50655940 : b < 50655940 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0244 b hb (by omega) (by omega)
          else
            if h_50655950 : b < 50655950 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0245 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0246 b hb (by omega) (by omega)
        else
          if h_50655980 : b < 50655980 then
            if h_50655970 : b < 50655970 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0247 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0248 b hb (by omega) (by omega)
          else
            if h_50655990 : b < 50655990 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0249 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0250 b hb (by omega) (by omega)
