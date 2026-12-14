-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s30
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T16:20:51.081064+00:00
-- url     : https://prove2.me/submissions/9eb8800f-e905-4437-9eb8-5a8dbdc27e54

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_8d.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1451
import Theorems.hex_f0.hex_cd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1452
import Theorems.hex_c6.hex_eb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1453
import Theorems.hex_a7.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1454
import Theorems.hex_02.hex_ca.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1455
import Theorems.hex_36.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1456
import Theorems.hex_74.hex_69.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1457
import Theorems.hex_1f.hex_62.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1458
import Theorems.hex_39.hex_57.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1459
import Theorems.hex_1f.hex_ef.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1460
import Theorems.hex_db.hex_b1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1461
import Theorems.hex_85.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1462
import Theorems.hex_90.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1463
import Theorems.hex_5b.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1464
import Theorems.hex_bd.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1465
import Theorems.hex_8f.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1466
import Theorems.hex_97.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1467
import Theorems.hex_8d.hex_60.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1468
import Theorems.hex_b4.hex_99.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1469
import Theorems.hex_97.hex_46.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1470
import Theorems.hex_f7.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1471
import Theorems.hex_8c.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1472
import Theorems.hex_f5.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1473
import Theorems.hex_01.hex_23.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1474
import Theorems.hex_09.hex_76.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1475
import Theorems.hex_95.hex_69.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1476
import Theorems.hex_c6.hex_7e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1477
import Theorems.hex_61.hex_3e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1478
import Theorems.hex_af.hex_23.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1479
import Theorems.hex_96.hex_e3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1480
import Theorems.hex_9a.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1481
import Theorems.hex_f2.hex_3f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1482
import Theorems.hex_78.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1483
import Theorems.hex_94.hex_f4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1484
import Theorems.hex_5d.hex_91.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1485
import Theorems.hex_61.hex_42.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1486
import Theorems.hex_5e.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1487
import Theorems.hex_86.hex_05.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1488
import Theorems.hex_0d.hex_c9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1489
import Theorems.hex_8c.hex_c0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1490
import Theorems.hex_88.hex_b0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1491
import Theorems.hex_75.hex_30.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1492
import Theorems.hex_9e.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1493
import Theorems.hex_96.hex_0b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1494
import Theorems.hex_0f.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1495
import Theorems.hex_25.hex_1b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1496
import Theorems.hex_1f.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1497
import Theorems.hex_a4.hex_1b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1498
import Theorems.hex_96.hex_fc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1499
import Theorems.hex_92.hex_07.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1500

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51414500 <= b) (hhi : b < 51415000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51414750 : b < 51414750 then
    if h_51414620 : b < 51414620 then
      if h_51414560 : b < 51414560 then
        if h_51414530 : b < 51414530 then
          if h_51414510 : b < 51414510 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1451 b hb (by omega) (by omega)
          else
            if h_51414520 : b < 51414520 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1452 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1453 b hb (by omega) (by omega)
        else
          if h_51414540 : b < 51414540 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1454 b hb (by omega) (by omega)
          else
            if h_51414550 : b < 51414550 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1455 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1456 b hb (by omega) (by omega)
      else
        if h_51414590 : b < 51414590 then
          if h_51414570 : b < 51414570 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1457 b hb (by omega) (by omega)
          else
            if h_51414580 : b < 51414580 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1458 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1459 b hb (by omega) (by omega)
        else
          if h_51414600 : b < 51414600 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1460 b hb (by omega) (by omega)
          else
            if h_51414610 : b < 51414610 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1461 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1462 b hb (by omega) (by omega)
    else
      if h_51414680 : b < 51414680 then
        if h_51414650 : b < 51414650 then
          if h_51414630 : b < 51414630 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1463 b hb (by omega) (by omega)
          else
            if h_51414640 : b < 51414640 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1464 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1465 b hb (by omega) (by omega)
        else
          if h_51414660 : b < 51414660 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1466 b hb (by omega) (by omega)
          else
            if h_51414670 : b < 51414670 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1467 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1468 b hb (by omega) (by omega)
      else
        if h_51414710 : b < 51414710 then
          if h_51414690 : b < 51414690 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1469 b hb (by omega) (by omega)
          else
            if h_51414700 : b < 51414700 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1470 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1471 b hb (by omega) (by omega)
        else
          if h_51414730 : b < 51414730 then
            if h_51414720 : b < 51414720 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1472 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1473 b hb (by omega) (by omega)
          else
            if h_51414740 : b < 51414740 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1474 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1475 b hb (by omega) (by omega)
  else
    if h_51414870 : b < 51414870 then
      if h_51414810 : b < 51414810 then
        if h_51414780 : b < 51414780 then
          if h_51414760 : b < 51414760 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1476 b hb (by omega) (by omega)
          else
            if h_51414770 : b < 51414770 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1477 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1478 b hb (by omega) (by omega)
        else
          if h_51414790 : b < 51414790 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1479 b hb (by omega) (by omega)
          else
            if h_51414800 : b < 51414800 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1480 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1481 b hb (by omega) (by omega)
      else
        if h_51414840 : b < 51414840 then
          if h_51414820 : b < 51414820 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1482 b hb (by omega) (by omega)
          else
            if h_51414830 : b < 51414830 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1483 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1484 b hb (by omega) (by omega)
        else
          if h_51414850 : b < 51414850 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1485 b hb (by omega) (by omega)
          else
            if h_51414860 : b < 51414860 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1486 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1487 b hb (by omega) (by omega)
    else
      if h_51414930 : b < 51414930 then
        if h_51414900 : b < 51414900 then
          if h_51414880 : b < 51414880 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1488 b hb (by omega) (by omega)
          else
            if h_51414890 : b < 51414890 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1489 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1490 b hb (by omega) (by omega)
        else
          if h_51414910 : b < 51414910 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1491 b hb (by omega) (by omega)
          else
            if h_51414920 : b < 51414920 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1492 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1493 b hb (by omega) (by omega)
      else
        if h_51414960 : b < 51414960 then
          if h_51414940 : b < 51414940 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1494 b hb (by omega) (by omega)
          else
            if h_51414950 : b < 51414950 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1495 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1496 b hb (by omega) (by omega)
        else
          if h_51414980 : b < 51414980 then
            if h_51414970 : b < 51414970 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1497 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1498 b hb (by omega) (by omega)
          else
            if h_51414990 : b < 51414990 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1499 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1500 b hb (by omega) (by omega)
