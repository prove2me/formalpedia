-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s70
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T16:04:50.881069+00:00
-- url     : https://prove2.me/submissions/df022f4c-5803-46b9-b7be-2ec350a707a2

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_9b.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3451
import Theorems.hex_06.hex_48.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3452
import Theorems.hex_0e.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3453
import Theorems.hex_fd.hex_33.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3454
import Theorems.hex_cc.hex_ef.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3455
import Theorems.hex_cd.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3456
import Theorems.hex_e4.hex_b1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3457
import Theorems.hex_89.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3458
import Theorems.hex_24.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3459
import Theorems.hex_d3.hex_5f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3460
import Theorems.hex_f2.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3461
import Theorems.hex_36.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3462
import Theorems.hex_3f.hex_2c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3463
import Theorems.hex_59.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3464
import Theorems.hex_c1.hex_b1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3465
import Theorems.hex_74.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3466
import Theorems.hex_72.hex_21.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3467
import Theorems.hex_e5.hex_e1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3468
import Theorems.hex_e1.hex_99.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3469
import Theorems.hex_d3.hex_fc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3470
import Theorems.hex_51.hex_50.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3471
import Theorems.hex_6e.hex_ad.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3472
import Theorems.hex_e4.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3473
import Theorems.hex_37.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3474
import Theorems.hex_ec.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3475
import Theorems.hex_8b.hex_ef.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3476
import Theorems.hex_ee.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3477
import Theorems.hex_75.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3478
import Theorems.hex_33.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3479
import Theorems.hex_49.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3480
import Theorems.hex_eb.hex_bb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3481
import Theorems.hex_8a.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3482
import Theorems.hex_e7.hex_d6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3483
import Theorems.hex_f6.hex_e2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3484
import Theorems.hex_7b.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3485
import Theorems.hex_fd.hex_2b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3486
import Theorems.hex_83.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3487
import Theorems.hex_2a.hex_02.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3488
import Theorems.hex_f8.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3489
import Theorems.hex_cd.hex_c2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3490
import Theorems.hex_ad.hex_47.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3491
import Theorems.hex_24.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3492
import Theorems.hex_0e.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3493
import Theorems.hex_b6.hex_29.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3494
import Theorems.hex_50.hex_c7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3495
import Theorems.hex_0a.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3496
import Theorems.hex_53.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3497
import Theorems.hex_ee.hex_4d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3498
import Theorems.hex_dd.hex_2e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3499
import Theorems.hex_96.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3500

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51234500 <= b) (hhi : b < 51235000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51234750 : b < 51234750 then
    if h_51234620 : b < 51234620 then
      if h_51234560 : b < 51234560 then
        if h_51234530 : b < 51234530 then
          if h_51234510 : b < 51234510 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3451 b hb (by omega) (by omega)
          else
            if h_51234520 : b < 51234520 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3452 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3453 b hb (by omega) (by omega)
        else
          if h_51234540 : b < 51234540 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3454 b hb (by omega) (by omega)
          else
            if h_51234550 : b < 51234550 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3455 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3456 b hb (by omega) (by omega)
      else
        if h_51234590 : b < 51234590 then
          if h_51234570 : b < 51234570 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3457 b hb (by omega) (by omega)
          else
            if h_51234580 : b < 51234580 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3458 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3459 b hb (by omega) (by omega)
        else
          if h_51234600 : b < 51234600 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3460 b hb (by omega) (by omega)
          else
            if h_51234610 : b < 51234610 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3461 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3462 b hb (by omega) (by omega)
    else
      if h_51234680 : b < 51234680 then
        if h_51234650 : b < 51234650 then
          if h_51234630 : b < 51234630 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3463 b hb (by omega) (by omega)
          else
            if h_51234640 : b < 51234640 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3464 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3465 b hb (by omega) (by omega)
        else
          if h_51234660 : b < 51234660 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3466 b hb (by omega) (by omega)
          else
            if h_51234670 : b < 51234670 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3467 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3468 b hb (by omega) (by omega)
      else
        if h_51234710 : b < 51234710 then
          if h_51234690 : b < 51234690 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3469 b hb (by omega) (by omega)
          else
            if h_51234700 : b < 51234700 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3470 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3471 b hb (by omega) (by omega)
        else
          if h_51234730 : b < 51234730 then
            if h_51234720 : b < 51234720 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3472 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3473 b hb (by omega) (by omega)
          else
            if h_51234740 : b < 51234740 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3474 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3475 b hb (by omega) (by omega)
  else
    if h_51234870 : b < 51234870 then
      if h_51234810 : b < 51234810 then
        if h_51234780 : b < 51234780 then
          if h_51234760 : b < 51234760 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3476 b hb (by omega) (by omega)
          else
            if h_51234770 : b < 51234770 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3477 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3478 b hb (by omega) (by omega)
        else
          if h_51234790 : b < 51234790 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3479 b hb (by omega) (by omega)
          else
            if h_51234800 : b < 51234800 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3480 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3481 b hb (by omega) (by omega)
      else
        if h_51234840 : b < 51234840 then
          if h_51234820 : b < 51234820 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3482 b hb (by omega) (by omega)
          else
            if h_51234830 : b < 51234830 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3483 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3484 b hb (by omega) (by omega)
        else
          if h_51234850 : b < 51234850 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3485 b hb (by omega) (by omega)
          else
            if h_51234860 : b < 51234860 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3486 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3487 b hb (by omega) (by omega)
    else
      if h_51234930 : b < 51234930 then
        if h_51234900 : b < 51234900 then
          if h_51234880 : b < 51234880 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3488 b hb (by omega) (by omega)
          else
            if h_51234890 : b < 51234890 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3489 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3490 b hb (by omega) (by omega)
        else
          if h_51234910 : b < 51234910 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3491 b hb (by omega) (by omega)
          else
            if h_51234920 : b < 51234920 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3492 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3493 b hb (by omega) (by omega)
      else
        if h_51234960 : b < 51234960 then
          if h_51234940 : b < 51234940 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3494 b hb (by omega) (by omega)
          else
            if h_51234950 : b < 51234950 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3495 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3496 b hb (by omega) (by omega)
        else
          if h_51234980 : b < 51234980 then
            if h_51234970 : b < 51234970 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3497 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3498 b hb (by omega) (by omega)
          else
            if h_51234990 : b < 51234990 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3499 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3500 b hb (by omega) (by omega)
