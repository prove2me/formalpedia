-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s10
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T04:32:46.751512+00:00
-- url     : https://prove2.me/submissions/0604e836-46cf-4c9f-9325-779b56182abf

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_f6.hex_5e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0451
import Theorems.hex_1c.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0452
import Theorems.hex_ba.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0453
import Theorems.hex_39.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0454
import Theorems.hex_f6.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0455
import Theorems.hex_3c.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0456
import Theorems.hex_8b.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0457
import Theorems.hex_39.hex_04.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0458
import Theorems.hex_0b.hex_a3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0459
import Theorems.hex_da.hex_3b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0460
import Theorems.hex_9e.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0461
import Theorems.hex_56.hex_bf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0462
import Theorems.hex_fa.hex_66.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0463
import Theorems.hex_ed.hex_f4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0464
import Theorems.hex_3c.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0465
import Theorems.hex_60.hex_cd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0466
import Theorems.hex_a7.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0467
import Theorems.hex_85.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0468
import Theorems.hex_d8.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0469
import Theorems.hex_0e.hex_76.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0470
import Theorems.hex_c1.hex_26.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0471
import Theorems.hex_49.hex_3f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0472
import Theorems.hex_34.hex_fa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0473
import Theorems.hex_83.hex_6a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0474
import Theorems.hex_ad.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0475
import Theorems.hex_c4.hex_ae.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0476
import Theorems.hex_05.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0477
import Theorems.hex_e2.hex_7b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0478
import Theorems.hex_a7.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0479
import Theorems.hex_92.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0480
import Theorems.hex_f6.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0481
import Theorems.hex_ed.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0482
import Theorems.hex_2f.hex_c0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0483
import Theorems.hex_0d.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0484
import Theorems.hex_be.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0485
import Theorems.hex_bc.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0486
import Theorems.hex_bc.hex_43.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0487
import Theorems.hex_55.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0488
import Theorems.hex_b8.hex_33.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0489
import Theorems.hex_0d.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0490
import Theorems.hex_73.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0491
import Theorems.hex_27.hex_6d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0492
import Theorems.hex_26.hex_a4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0493
import Theorems.hex_89.hex_00.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0494
import Theorems.hex_d6.hex_98.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0495
import Theorems.hex_9b.hex_ef.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0496
import Theorems.hex_7b.hex_95.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0497
import Theorems.hex_fc.hex_70.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0498
import Theorems.hex_95.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0499
import Theorems.hex_d5.hex_c5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0500

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51564500 <= b) (hhi : b < 51565000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51564750 : b < 51564750 then
    if h_51564620 : b < 51564620 then
      if h_51564560 : b < 51564560 then
        if h_51564530 : b < 51564530 then
          if h_51564510 : b < 51564510 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0451 b hb (by omega) (by omega)
          else
            if h_51564520 : b < 51564520 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0452 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0453 b hb (by omega) (by omega)
        else
          if h_51564540 : b < 51564540 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0454 b hb (by omega) (by omega)
          else
            if h_51564550 : b < 51564550 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0455 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0456 b hb (by omega) (by omega)
      else
        if h_51564590 : b < 51564590 then
          if h_51564570 : b < 51564570 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0457 b hb (by omega) (by omega)
          else
            if h_51564580 : b < 51564580 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0458 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0459 b hb (by omega) (by omega)
        else
          if h_51564600 : b < 51564600 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0460 b hb (by omega) (by omega)
          else
            if h_51564610 : b < 51564610 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0461 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0462 b hb (by omega) (by omega)
    else
      if h_51564680 : b < 51564680 then
        if h_51564650 : b < 51564650 then
          if h_51564630 : b < 51564630 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0463 b hb (by omega) (by omega)
          else
            if h_51564640 : b < 51564640 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0464 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0465 b hb (by omega) (by omega)
        else
          if h_51564660 : b < 51564660 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0466 b hb (by omega) (by omega)
          else
            if h_51564670 : b < 51564670 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0467 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0468 b hb (by omega) (by omega)
      else
        if h_51564710 : b < 51564710 then
          if h_51564690 : b < 51564690 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0469 b hb (by omega) (by omega)
          else
            if h_51564700 : b < 51564700 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0470 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0471 b hb (by omega) (by omega)
        else
          if h_51564730 : b < 51564730 then
            if h_51564720 : b < 51564720 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0472 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0473 b hb (by omega) (by omega)
          else
            if h_51564740 : b < 51564740 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0474 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0475 b hb (by omega) (by omega)
  else
    if h_51564870 : b < 51564870 then
      if h_51564810 : b < 51564810 then
        if h_51564780 : b < 51564780 then
          if h_51564760 : b < 51564760 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0476 b hb (by omega) (by omega)
          else
            if h_51564770 : b < 51564770 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0477 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0478 b hb (by omega) (by omega)
        else
          if h_51564790 : b < 51564790 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0479 b hb (by omega) (by omega)
          else
            if h_51564800 : b < 51564800 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0480 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0481 b hb (by omega) (by omega)
      else
        if h_51564840 : b < 51564840 then
          if h_51564820 : b < 51564820 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0482 b hb (by omega) (by omega)
          else
            if h_51564830 : b < 51564830 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0483 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0484 b hb (by omega) (by omega)
        else
          if h_51564850 : b < 51564850 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0485 b hb (by omega) (by omega)
          else
            if h_51564860 : b < 51564860 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0486 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0487 b hb (by omega) (by omega)
    else
      if h_51564930 : b < 51564930 then
        if h_51564900 : b < 51564900 then
          if h_51564880 : b < 51564880 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0488 b hb (by omega) (by omega)
          else
            if h_51564890 : b < 51564890 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0489 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0490 b hb (by omega) (by omega)
        else
          if h_51564910 : b < 51564910 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0491 b hb (by omega) (by omega)
          else
            if h_51564920 : b < 51564920 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0492 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0493 b hb (by omega) (by omega)
      else
        if h_51564960 : b < 51564960 then
          if h_51564940 : b < 51564940 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0494 b hb (by omega) (by omega)
          else
            if h_51564950 : b < 51564950 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0495 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0496 b hb (by omega) (by omega)
        else
          if h_51564980 : b < 51564980 then
            if h_51564970 : b < 51564970 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0497 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0498 b hb (by omega) (by omega)
          else
            if h_51564990 : b < 51564990 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0499 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0500 b hb (by omega) (by omega)
