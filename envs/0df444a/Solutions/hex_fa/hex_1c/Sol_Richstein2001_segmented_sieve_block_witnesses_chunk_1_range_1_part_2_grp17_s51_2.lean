-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_s51
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T04:42:27.605143+00:00
-- url     : https://prove2.me/submissions/834684f9-35f3-487a-afa8-c9f5d18e9b48

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_98.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2501
import Theorems.hex_47.hex_43.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2502
import Theorems.hex_66.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2503
import Theorems.hex_26.hex_0a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2504
import Theorems.hex_34.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2505
import Theorems.hex_9d.hex_33.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2506
import Theorems.hex_95.hex_0b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2507
import Theorems.hex_7a.hex_ee.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2508
import Theorems.hex_f3.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2509
import Theorems.hex_53.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2510
import Theorems.hex_72.hex_5d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2511
import Theorems.hex_30.hex_99.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2512
import Theorems.hex_89.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2513
import Theorems.hex_0f.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2514
import Theorems.hex_2a.hex_17.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2515
import Theorems.hex_bb.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2516
import Theorems.hex_64.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2517
import Theorems.hex_2c.hex_78.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2518
import Theorems.hex_9f.hex_ef.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2519
import Theorems.hex_3f.hex_0a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2520
import Theorems.hex_67.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2521
import Theorems.hex_59.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2522
import Theorems.hex_2b.hex_df.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2523
import Theorems.hex_11.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2524
import Theorems.hex_fd.hex_ae.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2525
import Theorems.hex_c4.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2526
import Theorems.hex_31.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2527
import Theorems.hex_cf.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2528
import Theorems.hex_9e.hex_5e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2529
import Theorems.hex_ca.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2530
import Theorems.hex_8e.hex_9f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2531
import Theorems.hex_95.hex_43.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2532
import Theorems.hex_cc.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2533
import Theorems.hex_00.hex_ab.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2534
import Theorems.hex_8a.hex_07.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2535
import Theorems.hex_25.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2536
import Theorems.hex_c8.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2537
import Theorems.hex_27.hex_ad.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2538
import Theorems.hex_74.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2539
import Theorems.hex_31.hex_50.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2540
import Theorems.hex_69.hex_46.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2541
import Theorems.hex_fe.hex_9c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2542
import Theorems.hex_f4.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2543
import Theorems.hex_db.hex_df.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2544
import Theorems.hex_ce.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2545
import Theorems.hex_d1.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2546
import Theorems.hex_43.hex_e1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2547
import Theorems.hex_a0.hex_0b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2548
import Theorems.hex_19.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2549
import Theorems.hex_63.hex_21.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2550

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51665000 <= b) (hhi : b < 51665500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51665250 : b < 51665250 then
    if h_51665120 : b < 51665120 then
      if h_51665060 : b < 51665060 then
        if h_51665030 : b < 51665030 then
          if h_51665010 : b < 51665010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2501 b hb (by omega) (by omega)
          else
            if h_51665020 : b < 51665020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2502 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2503 b hb (by omega) (by omega)
        else
          if h_51665040 : b < 51665040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2504 b hb (by omega) (by omega)
          else
            if h_51665050 : b < 51665050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2505 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2506 b hb (by omega) (by omega)
      else
        if h_51665090 : b < 51665090 then
          if h_51665070 : b < 51665070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2507 b hb (by omega) (by omega)
          else
            if h_51665080 : b < 51665080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2508 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2509 b hb (by omega) (by omega)
        else
          if h_51665100 : b < 51665100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2510 b hb (by omega) (by omega)
          else
            if h_51665110 : b < 51665110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2511 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2512 b hb (by omega) (by omega)
    else
      if h_51665180 : b < 51665180 then
        if h_51665150 : b < 51665150 then
          if h_51665130 : b < 51665130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2513 b hb (by omega) (by omega)
          else
            if h_51665140 : b < 51665140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2514 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2515 b hb (by omega) (by omega)
        else
          if h_51665160 : b < 51665160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2516 b hb (by omega) (by omega)
          else
            if h_51665170 : b < 51665170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2517 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2518 b hb (by omega) (by omega)
      else
        if h_51665210 : b < 51665210 then
          if h_51665190 : b < 51665190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2519 b hb (by omega) (by omega)
          else
            if h_51665200 : b < 51665200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2520 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2521 b hb (by omega) (by omega)
        else
          if h_51665230 : b < 51665230 then
            if h_51665220 : b < 51665220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2522 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2523 b hb (by omega) (by omega)
          else
            if h_51665240 : b < 51665240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2524 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2525 b hb (by omega) (by omega)
  else
    if h_51665370 : b < 51665370 then
      if h_51665310 : b < 51665310 then
        if h_51665280 : b < 51665280 then
          if h_51665260 : b < 51665260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2526 b hb (by omega) (by omega)
          else
            if h_51665270 : b < 51665270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2527 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2528 b hb (by omega) (by omega)
        else
          if h_51665290 : b < 51665290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2529 b hb (by omega) (by omega)
          else
            if h_51665300 : b < 51665300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2530 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2531 b hb (by omega) (by omega)
      else
        if h_51665340 : b < 51665340 then
          if h_51665320 : b < 51665320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2532 b hb (by omega) (by omega)
          else
            if h_51665330 : b < 51665330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2533 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2534 b hb (by omega) (by omega)
        else
          if h_51665350 : b < 51665350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2535 b hb (by omega) (by omega)
          else
            if h_51665360 : b < 51665360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2536 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2537 b hb (by omega) (by omega)
    else
      if h_51665430 : b < 51665430 then
        if h_51665400 : b < 51665400 then
          if h_51665380 : b < 51665380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2538 b hb (by omega) (by omega)
          else
            if h_51665390 : b < 51665390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2539 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2540 b hb (by omega) (by omega)
        else
          if h_51665410 : b < 51665410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2541 b hb (by omega) (by omega)
          else
            if h_51665420 : b < 51665420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2542 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2543 b hb (by omega) (by omega)
      else
        if h_51665460 : b < 51665460 then
          if h_51665440 : b < 51665440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2544 b hb (by omega) (by omega)
          else
            if h_51665450 : b < 51665450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2545 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2546 b hb (by omega) (by omega)
        else
          if h_51665480 : b < 51665480 then
            if h_51665470 : b < 51665470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2547 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2548 b hb (by omega) (by omega)
          else
            if h_51665490 : b < 51665490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2549 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2550 b hb (by omega) (by omega)
