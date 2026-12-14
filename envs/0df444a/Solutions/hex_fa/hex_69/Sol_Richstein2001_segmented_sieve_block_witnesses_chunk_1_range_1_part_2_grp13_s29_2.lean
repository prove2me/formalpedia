-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_s29
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T16:27:10.046673+00:00
-- url     : https://prove2.me/submissions/fa550b6f-215b-4f02-b8ee-414604def1db

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_68.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1401
import Theorems.hex_a3.hex_f4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1402
import Theorems.hex_5b.hex_f1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1403
import Theorems.hex_db.hex_9d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1404
import Theorems.hex_df.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1405
import Theorems.hex_11.hex_65.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1406
import Theorems.hex_d5.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1407
import Theorems.hex_5a.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1408
import Theorems.hex_50.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1409
import Theorems.hex_29.hex_99.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1410
import Theorems.hex_ca.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1411
import Theorems.hex_f4.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1412
import Theorems.hex_5a.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1413
import Theorems.hex_eb.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1414
import Theorems.hex_4b.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1415
import Theorems.hex_aa.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1416
import Theorems.hex_56.hex_ec.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1417
import Theorems.hex_37.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1418
import Theorems.hex_c4.hex_88.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1419
import Theorems.hex_56.hex_3f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1420
import Theorems.hex_46.hex_a7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1421
import Theorems.hex_47.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1422
import Theorems.hex_d1.hex_ad.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1423
import Theorems.hex_37.hex_0b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1424
import Theorems.hex_13.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1425
import Theorems.hex_52.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1426
import Theorems.hex_7f.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1427
import Theorems.hex_32.hex_f6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1428
import Theorems.hex_78.hex_38.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1429
import Theorems.hex_81.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1430
import Theorems.hex_fb.hex_95.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1431
import Theorems.hex_0b.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1432
import Theorems.hex_61.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1433
import Theorems.hex_4e.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1434
import Theorems.hex_45.hex_7c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1435
import Theorems.hex_79.hex_f1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1436
import Theorems.hex_d0.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1437
import Theorems.hex_cd.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1438
import Theorems.hex_c6.hex_b3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1439
import Theorems.hex_a7.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1440
import Theorems.hex_08.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1441
import Theorems.hex_e8.hex_f9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1442
import Theorems.hex_1b.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1443
import Theorems.hex_75.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1444
import Theorems.hex_4c.hex_c0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1445
import Theorems.hex_83.hex_78.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1446
import Theorems.hex_8e.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1447
import Theorems.hex_58.hex_c5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1448
import Theorems.hex_02.hex_39.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1449
import Theorems.hex_4a.hex_23.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1450

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51494000 <= b) (hhi : b < 51494500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51494250 : b < 51494250 then
    if h_51494120 : b < 51494120 then
      if h_51494060 : b < 51494060 then
        if h_51494030 : b < 51494030 then
          if h_51494010 : b < 51494010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1401 b hb (by omega) (by omega)
          else
            if h_51494020 : b < 51494020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1402 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1403 b hb (by omega) (by omega)
        else
          if h_51494040 : b < 51494040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1404 b hb (by omega) (by omega)
          else
            if h_51494050 : b < 51494050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1405 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1406 b hb (by omega) (by omega)
      else
        if h_51494090 : b < 51494090 then
          if h_51494070 : b < 51494070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1407 b hb (by omega) (by omega)
          else
            if h_51494080 : b < 51494080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1408 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1409 b hb (by omega) (by omega)
        else
          if h_51494100 : b < 51494100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1410 b hb (by omega) (by omega)
          else
            if h_51494110 : b < 51494110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1411 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1412 b hb (by omega) (by omega)
    else
      if h_51494180 : b < 51494180 then
        if h_51494150 : b < 51494150 then
          if h_51494130 : b < 51494130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1413 b hb (by omega) (by omega)
          else
            if h_51494140 : b < 51494140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1414 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1415 b hb (by omega) (by omega)
        else
          if h_51494160 : b < 51494160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1416 b hb (by omega) (by omega)
          else
            if h_51494170 : b < 51494170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1417 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1418 b hb (by omega) (by omega)
      else
        if h_51494210 : b < 51494210 then
          if h_51494190 : b < 51494190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1419 b hb (by omega) (by omega)
          else
            if h_51494200 : b < 51494200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1420 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1421 b hb (by omega) (by omega)
        else
          if h_51494230 : b < 51494230 then
            if h_51494220 : b < 51494220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1422 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1423 b hb (by omega) (by omega)
          else
            if h_51494240 : b < 51494240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1424 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1425 b hb (by omega) (by omega)
  else
    if h_51494370 : b < 51494370 then
      if h_51494310 : b < 51494310 then
        if h_51494280 : b < 51494280 then
          if h_51494260 : b < 51494260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1426 b hb (by omega) (by omega)
          else
            if h_51494270 : b < 51494270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1427 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1428 b hb (by omega) (by omega)
        else
          if h_51494290 : b < 51494290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1429 b hb (by omega) (by omega)
          else
            if h_51494300 : b < 51494300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1430 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1431 b hb (by omega) (by omega)
      else
        if h_51494340 : b < 51494340 then
          if h_51494320 : b < 51494320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1432 b hb (by omega) (by omega)
          else
            if h_51494330 : b < 51494330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1433 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1434 b hb (by omega) (by omega)
        else
          if h_51494350 : b < 51494350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1435 b hb (by omega) (by omega)
          else
            if h_51494360 : b < 51494360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1436 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1437 b hb (by omega) (by omega)
    else
      if h_51494430 : b < 51494430 then
        if h_51494400 : b < 51494400 then
          if h_51494380 : b < 51494380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1438 b hb (by omega) (by omega)
          else
            if h_51494390 : b < 51494390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1439 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1440 b hb (by omega) (by omega)
        else
          if h_51494410 : b < 51494410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1441 b hb (by omega) (by omega)
          else
            if h_51494420 : b < 51494420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1442 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1443 b hb (by omega) (by omega)
      else
        if h_51494460 : b < 51494460 then
          if h_51494440 : b < 51494440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1444 b hb (by omega) (by omega)
          else
            if h_51494450 : b < 51494450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1445 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1446 b hb (by omega) (by omega)
        else
          if h_51494480 : b < 51494480 then
            if h_51494470 : b < 51494470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1447 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1448 b hb (by omega) (by omega)
          else
            if h_51494490 : b < 51494490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1449 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1450 b hb (by omega) (by omega)
