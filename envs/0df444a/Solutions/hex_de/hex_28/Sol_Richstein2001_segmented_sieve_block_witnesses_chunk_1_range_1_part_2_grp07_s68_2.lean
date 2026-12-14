-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s68
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T16:07:57.622778+00:00
-- url     : https://prove2.me/submissions/a654863c-e8d8-42d2-9f32-8fbdaa1ce15c

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_c3.hex_7e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3351
import Theorems.hex_16.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3352
import Theorems.hex_df.hex_e3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3353
import Theorems.hex_bc.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3354
import Theorems.hex_37.hex_47.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3355
import Theorems.hex_2b.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3356
import Theorems.hex_fc.hex_c7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3357
import Theorems.hex_db.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3358
import Theorems.hex_bd.hex_3b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3359
import Theorems.hex_90.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3360
import Theorems.hex_cf.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3361
import Theorems.hex_91.hex_f1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3362
import Theorems.hex_03.hex_05.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3363
import Theorems.hex_63.hex_9d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3364
import Theorems.hex_53.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3365
import Theorems.hex_e3.hex_2e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3366
import Theorems.hex_1e.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3367
import Theorems.hex_83.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3368
import Theorems.hex_99.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3369
import Theorems.hex_4d.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3370
import Theorems.hex_fd.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3371
import Theorems.hex_61.hex_11.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3372
import Theorems.hex_71.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3373
import Theorems.hex_cd.hex_c7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3374
import Theorems.hex_c0.hex_27.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3375
import Theorems.hex_79.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3376
import Theorems.hex_97.hex_a6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3377
import Theorems.hex_c0.hex_78.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3378
import Theorems.hex_42.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3379
import Theorems.hex_d0.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3380
import Theorems.hex_56.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3381
import Theorems.hex_b7.hex_11.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3382
import Theorems.hex_83.hex_c0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3383
import Theorems.hex_70.hex_e7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3384
import Theorems.hex_7b.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3385
import Theorems.hex_73.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3386
import Theorems.hex_30.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3387
import Theorems.hex_e2.hex_ec.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3388
import Theorems.hex_40.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3389
import Theorems.hex_d7.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3390
import Theorems.hex_13.hex_ad.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3391
import Theorems.hex_81.hex_33.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3392
import Theorems.hex_c6.hex_2b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3393
import Theorems.hex_b3.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3394
import Theorems.hex_13.hex_9c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3395
import Theorems.hex_f7.hex_03.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3396
import Theorems.hex_03.hex_e9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3397
import Theorems.hex_92.hex_4c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3398
import Theorems.hex_55.hex_c3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3399
import Theorems.hex_b0.hex_18.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3400

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51273500 <= b) (hhi : b < 51274000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51273750 : b < 51273750 then
    if h_51273620 : b < 51273620 then
      if h_51273560 : b < 51273560 then
        if h_51273530 : b < 51273530 then
          if h_51273510 : b < 51273510 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3351 b hb (by omega) (by omega)
          else
            if h_51273520 : b < 51273520 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3352 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3353 b hb (by omega) (by omega)
        else
          if h_51273540 : b < 51273540 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3354 b hb (by omega) (by omega)
          else
            if h_51273550 : b < 51273550 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3355 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3356 b hb (by omega) (by omega)
      else
        if h_51273590 : b < 51273590 then
          if h_51273570 : b < 51273570 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3357 b hb (by omega) (by omega)
          else
            if h_51273580 : b < 51273580 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3358 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3359 b hb (by omega) (by omega)
        else
          if h_51273600 : b < 51273600 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3360 b hb (by omega) (by omega)
          else
            if h_51273610 : b < 51273610 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3361 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3362 b hb (by omega) (by omega)
    else
      if h_51273680 : b < 51273680 then
        if h_51273650 : b < 51273650 then
          if h_51273630 : b < 51273630 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3363 b hb (by omega) (by omega)
          else
            if h_51273640 : b < 51273640 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3364 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3365 b hb (by omega) (by omega)
        else
          if h_51273660 : b < 51273660 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3366 b hb (by omega) (by omega)
          else
            if h_51273670 : b < 51273670 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3367 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3368 b hb (by omega) (by omega)
      else
        if h_51273710 : b < 51273710 then
          if h_51273690 : b < 51273690 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3369 b hb (by omega) (by omega)
          else
            if h_51273700 : b < 51273700 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3370 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3371 b hb (by omega) (by omega)
        else
          if h_51273730 : b < 51273730 then
            if h_51273720 : b < 51273720 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3372 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3373 b hb (by omega) (by omega)
          else
            if h_51273740 : b < 51273740 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3374 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3375 b hb (by omega) (by omega)
  else
    if h_51273870 : b < 51273870 then
      if h_51273810 : b < 51273810 then
        if h_51273780 : b < 51273780 then
          if h_51273760 : b < 51273760 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3376 b hb (by omega) (by omega)
          else
            if h_51273770 : b < 51273770 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3377 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3378 b hb (by omega) (by omega)
        else
          if h_51273790 : b < 51273790 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3379 b hb (by omega) (by omega)
          else
            if h_51273800 : b < 51273800 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3380 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3381 b hb (by omega) (by omega)
      else
        if h_51273840 : b < 51273840 then
          if h_51273820 : b < 51273820 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3382 b hb (by omega) (by omega)
          else
            if h_51273830 : b < 51273830 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3383 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3384 b hb (by omega) (by omega)
        else
          if h_51273850 : b < 51273850 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3385 b hb (by omega) (by omega)
          else
            if h_51273860 : b < 51273860 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3386 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3387 b hb (by omega) (by omega)
    else
      if h_51273930 : b < 51273930 then
        if h_51273900 : b < 51273900 then
          if h_51273880 : b < 51273880 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3388 b hb (by omega) (by omega)
          else
            if h_51273890 : b < 51273890 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3389 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3390 b hb (by omega) (by omega)
        else
          if h_51273910 : b < 51273910 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3391 b hb (by omega) (by omega)
          else
            if h_51273920 : b < 51273920 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3392 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3393 b hb (by omega) (by omega)
      else
        if h_51273960 : b < 51273960 then
          if h_51273940 : b < 51273940 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3394 b hb (by omega) (by omega)
          else
            if h_51273950 : b < 51273950 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3395 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3396 b hb (by omega) (by omega)
        else
          if h_51273980 : b < 51273980 then
            if h_51273970 : b < 51273970 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3397 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3398 b hb (by omega) (by omega)
          else
            if h_51273990 : b < 51273990 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3399 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k3400 b hb (by omega) (by omega)
