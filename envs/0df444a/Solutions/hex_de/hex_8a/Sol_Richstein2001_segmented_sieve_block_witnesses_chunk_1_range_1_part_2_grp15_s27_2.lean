-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s27
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T04:32:19.988082+00:00
-- url     : https://prove2.me/submissions/a01bf374-4596-4914-aede-8ca820690583

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_01.hex_41.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1301
import Theorems.hex_11.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1302
import Theorems.hex_6e.hex_99.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1303
import Theorems.hex_64.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1304
import Theorems.hex_21.hex_1b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1305
import Theorems.hex_e4.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1306
import Theorems.hex_26.hex_3e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1307
import Theorems.hex_5e.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1308
import Theorems.hex_5a.hex_ab.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1309
import Theorems.hex_0a.hex_a7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1310
import Theorems.hex_96.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1311
import Theorems.hex_7d.hex_46.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1312
import Theorems.hex_2e.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1313
import Theorems.hex_98.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1314
import Theorems.hex_34.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1315
import Theorems.hex_3c.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1316
import Theorems.hex_ec.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1317
import Theorems.hex_cf.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1318
import Theorems.hex_71.hex_f6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1319
import Theorems.hex_ff.hex_fc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1320
import Theorems.hex_62.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1321
import Theorems.hex_4e.hex_a4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1322
import Theorems.hex_57.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1323
import Theorems.hex_f2.hex_88.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1324
import Theorems.hex_93.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1325
import Theorems.hex_99.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1326
import Theorems.hex_ab.hex_c0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1327
import Theorems.hex_86.hex_0e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1328
import Theorems.hex_9b.hex_b2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1329
import Theorems.hex_05.hex_cd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1330
import Theorems.hex_d6.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1331
import Theorems.hex_c1.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1332
import Theorems.hex_29.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1333
import Theorems.hex_0e.hex_a7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1334
import Theorems.hex_16.hex_67.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1335
import Theorems.hex_5e.hex_85.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1336
import Theorems.hex_a0.hex_76.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1337
import Theorems.hex_9d.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1338
import Theorems.hex_53.hex_6b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1339
import Theorems.hex_ef.hex_fb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1340
import Theorems.hex_38.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1341
import Theorems.hex_46.hex_ef.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1342
import Theorems.hex_f0.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1343
import Theorems.hex_5e.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1344
import Theorems.hex_42.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1345
import Theorems.hex_7c.hex_90.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1346
import Theorems.hex_92.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1347
import Theorems.hex_72.hex_00.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1348
import Theorems.hex_e3.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1349
import Theorems.hex_eb.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1350

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51573000 <= b) (hhi : b < 51573500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51573250 : b < 51573250 then
    if h_51573120 : b < 51573120 then
      if h_51573060 : b < 51573060 then
        if h_51573030 : b < 51573030 then
          if h_51573010 : b < 51573010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1301 b hb (by omega) (by omega)
          else
            if h_51573020 : b < 51573020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1302 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1303 b hb (by omega) (by omega)
        else
          if h_51573040 : b < 51573040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1304 b hb (by omega) (by omega)
          else
            if h_51573050 : b < 51573050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1305 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1306 b hb (by omega) (by omega)
      else
        if h_51573090 : b < 51573090 then
          if h_51573070 : b < 51573070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1307 b hb (by omega) (by omega)
          else
            if h_51573080 : b < 51573080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1308 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1309 b hb (by omega) (by omega)
        else
          if h_51573100 : b < 51573100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1310 b hb (by omega) (by omega)
          else
            if h_51573110 : b < 51573110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1311 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1312 b hb (by omega) (by omega)
    else
      if h_51573180 : b < 51573180 then
        if h_51573150 : b < 51573150 then
          if h_51573130 : b < 51573130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1313 b hb (by omega) (by omega)
          else
            if h_51573140 : b < 51573140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1314 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1315 b hb (by omega) (by omega)
        else
          if h_51573160 : b < 51573160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1316 b hb (by omega) (by omega)
          else
            if h_51573170 : b < 51573170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1317 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1318 b hb (by omega) (by omega)
      else
        if h_51573210 : b < 51573210 then
          if h_51573190 : b < 51573190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1319 b hb (by omega) (by omega)
          else
            if h_51573200 : b < 51573200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1320 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1321 b hb (by omega) (by omega)
        else
          if h_51573230 : b < 51573230 then
            if h_51573220 : b < 51573220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1322 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1323 b hb (by omega) (by omega)
          else
            if h_51573240 : b < 51573240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1324 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1325 b hb (by omega) (by omega)
  else
    if h_51573370 : b < 51573370 then
      if h_51573310 : b < 51573310 then
        if h_51573280 : b < 51573280 then
          if h_51573260 : b < 51573260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1326 b hb (by omega) (by omega)
          else
            if h_51573270 : b < 51573270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1327 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1328 b hb (by omega) (by omega)
        else
          if h_51573290 : b < 51573290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1329 b hb (by omega) (by omega)
          else
            if h_51573300 : b < 51573300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1330 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1331 b hb (by omega) (by omega)
      else
        if h_51573340 : b < 51573340 then
          if h_51573320 : b < 51573320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1332 b hb (by omega) (by omega)
          else
            if h_51573330 : b < 51573330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1333 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1334 b hb (by omega) (by omega)
        else
          if h_51573350 : b < 51573350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1335 b hb (by omega) (by omega)
          else
            if h_51573360 : b < 51573360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1336 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1337 b hb (by omega) (by omega)
    else
      if h_51573430 : b < 51573430 then
        if h_51573400 : b < 51573400 then
          if h_51573380 : b < 51573380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1338 b hb (by omega) (by omega)
          else
            if h_51573390 : b < 51573390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1339 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1340 b hb (by omega) (by omega)
        else
          if h_51573410 : b < 51573410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1341 b hb (by omega) (by omega)
          else
            if h_51573420 : b < 51573420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1342 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1343 b hb (by omega) (by omega)
      else
        if h_51573460 : b < 51573460 then
          if h_51573440 : b < 51573440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1344 b hb (by omega) (by omega)
          else
            if h_51573450 : b < 51573450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1345 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1346 b hb (by omega) (by omega)
        else
          if h_51573480 : b < 51573480 then
            if h_51573470 : b < 51573470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1347 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1348 b hb (by omega) (by omega)
          else
            if h_51573490 : b < 51573490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1349 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1350 b hb (by omega) (by omega)
