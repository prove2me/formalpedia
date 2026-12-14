-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_s05
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T15:52:46.08868+00:00
-- url     : https://prove2.me/submissions/68cff5b6-d355-428c-b3df-37e2a6fe45f1

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_53.hex_e9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0201
import Theorems.hex_e8.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0202
import Theorems.hex_df.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0203
import Theorems.hex_47.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0204
import Theorems.hex_1a.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0205
import Theorems.hex_90.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0206
import Theorems.hex_d8.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0207
import Theorems.hex_89.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0208
import Theorems.hex_2e.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0209
import Theorems.hex_a9.hex_90.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0210
import Theorems.hex_2b.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0211
import Theorems.hex_6e.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0212
import Theorems.hex_88.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0213
import Theorems.hex_51.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0214
import Theorems.hex_d6.hex_e3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0215
import Theorems.hex_95.hex_e3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0216
import Theorems.hex_bf.hex_76.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0217
import Theorems.hex_d3.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0218
import Theorems.hex_84.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0219
import Theorems.hex_b0.hex_f3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0220
import Theorems.hex_f8.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0221
import Theorems.hex_9c.hex_5b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0222
import Theorems.hex_48.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0223
import Theorems.hex_4f.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0224
import Theorems.hex_2c.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0225
import Theorems.hex_9b.hex_50.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0226
import Theorems.hex_be.hex_66.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0227
import Theorems.hex_94.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0228
import Theorems.hex_45.hex_5b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0229
import Theorems.hex_f1.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0230
import Theorems.hex_c1.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0231
import Theorems.hex_36.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0232
import Theorems.hex_45.hex_30.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0233
import Theorems.hex_f3.hex_70.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0234
import Theorems.hex_c8.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0235
import Theorems.hex_fe.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0236
import Theorems.hex_11.hex_0b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0237
import Theorems.hex_df.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0238
import Theorems.hex_23.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0239
import Theorems.hex_be.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0240
import Theorems.hex_d4.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0241
import Theorems.hex_15.hex_43.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0242
import Theorems.hex_03.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0243
import Theorems.hex_19.hex_e6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0244
import Theorems.hex_dc.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0245
import Theorems.hex_d7.hex_34.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0246
import Theorems.hex_d1.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0247
import Theorems.hex_f7.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0248
import Theorems.hex_2f.hex_69.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0249
import Theorems.hex_d2.hex_ca.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0250

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50061500 <= b) (hhi : b < 50062000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_50061750 : b < 50061750 then
    if h_50061620 : b < 50061620 then
      if h_50061560 : b < 50061560 then
        if h_50061530 : b < 50061530 then
          if h_50061510 : b < 50061510 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0201 b hb (by omega) (by omega)
          else
            if h_50061520 : b < 50061520 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0202 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0203 b hb (by omega) (by omega)
        else
          if h_50061540 : b < 50061540 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0204 b hb (by omega) (by omega)
          else
            if h_50061550 : b < 50061550 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0205 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0206 b hb (by omega) (by omega)
      else
        if h_50061590 : b < 50061590 then
          if h_50061570 : b < 50061570 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0207 b hb (by omega) (by omega)
          else
            if h_50061580 : b < 50061580 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0208 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0209 b hb (by omega) (by omega)
        else
          if h_50061600 : b < 50061600 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0210 b hb (by omega) (by omega)
          else
            if h_50061610 : b < 50061610 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0211 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0212 b hb (by omega) (by omega)
    else
      if h_50061680 : b < 50061680 then
        if h_50061650 : b < 50061650 then
          if h_50061630 : b < 50061630 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0213 b hb (by omega) (by omega)
          else
            if h_50061640 : b < 50061640 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0214 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0215 b hb (by omega) (by omega)
        else
          if h_50061660 : b < 50061660 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0216 b hb (by omega) (by omega)
          else
            if h_50061670 : b < 50061670 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0217 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0218 b hb (by omega) (by omega)
      else
        if h_50061710 : b < 50061710 then
          if h_50061690 : b < 50061690 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0219 b hb (by omega) (by omega)
          else
            if h_50061700 : b < 50061700 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0220 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0221 b hb (by omega) (by omega)
        else
          if h_50061730 : b < 50061730 then
            if h_50061720 : b < 50061720 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0222 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0223 b hb (by omega) (by omega)
          else
            if h_50061740 : b < 50061740 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0224 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0225 b hb (by omega) (by omega)
  else
    if h_50061870 : b < 50061870 then
      if h_50061810 : b < 50061810 then
        if h_50061780 : b < 50061780 then
          if h_50061760 : b < 50061760 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0226 b hb (by omega) (by omega)
          else
            if h_50061770 : b < 50061770 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0227 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0228 b hb (by omega) (by omega)
        else
          if h_50061790 : b < 50061790 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0229 b hb (by omega) (by omega)
          else
            if h_50061800 : b < 50061800 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0230 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0231 b hb (by omega) (by omega)
      else
        if h_50061840 : b < 50061840 then
          if h_50061820 : b < 50061820 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0232 b hb (by omega) (by omega)
          else
            if h_50061830 : b < 50061830 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0233 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0234 b hb (by omega) (by omega)
        else
          if h_50061850 : b < 50061850 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0235 b hb (by omega) (by omega)
          else
            if h_50061860 : b < 50061860 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0236 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0237 b hb (by omega) (by omega)
    else
      if h_50061930 : b < 50061930 then
        if h_50061900 : b < 50061900 then
          if h_50061880 : b < 50061880 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0238 b hb (by omega) (by omega)
          else
            if h_50061890 : b < 50061890 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0239 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0240 b hb (by omega) (by omega)
        else
          if h_50061910 : b < 50061910 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0241 b hb (by omega) (by omega)
          else
            if h_50061920 : b < 50061920 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0242 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0243 b hb (by omega) (by omega)
      else
        if h_50061960 : b < 50061960 then
          if h_50061940 : b < 50061940 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0244 b hb (by omega) (by omega)
          else
            if h_50061950 : b < 50061950 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0245 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0246 b hb (by omega) (by omega)
        else
          if h_50061980 : b < 50061980 then
            if h_50061970 : b < 50061970 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0247 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0248 b hb (by omega) (by omega)
          else
            if h_50061990 : b < 50061990 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0249 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k0250 b hb (by omega) (by omega)
