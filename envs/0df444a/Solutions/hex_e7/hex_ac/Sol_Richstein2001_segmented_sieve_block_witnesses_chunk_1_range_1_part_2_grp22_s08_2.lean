-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_s08
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:05:35.664254+00:00
-- url     : https://prove2.me/submissions/3b359e57-6d0b-44f2-9161-d0633af5d481

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_f0.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0351
import Theorems.hex_ed.hex_42.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0352
import Theorems.hex_6c.hex_b1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0353
import Theorems.hex_a5.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0354
import Theorems.hex_a2.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0355
import Theorems.hex_4f.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0356
import Theorems.hex_7d.hex_2e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0357
import Theorems.hex_fb.hex_34.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0358
import Theorems.hex_36.hex_b0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0359
import Theorems.hex_c9.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0360
import Theorems.hex_7d.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0361
import Theorems.hex_a0.hex_5a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0362
import Theorems.hex_cc.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0363
import Theorems.hex_fa.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0364
import Theorems.hex_7d.hex_cd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0365
import Theorems.hex_31.hex_04.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0366
import Theorems.hex_be.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0367
import Theorems.hex_01.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0368
import Theorems.hex_c2.hex_b1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0369
import Theorems.hex_31.hex_b3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0370
import Theorems.hex_81.hex_5d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0371
import Theorems.hex_df.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0372
import Theorems.hex_7a.hex_c9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0373
import Theorems.hex_a7.hex_4c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0374
import Theorems.hex_ea.hex_41.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0375
import Theorems.hex_7a.hex_00.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0376
import Theorems.hex_81.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0377
import Theorems.hex_26.hex_3e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0378
import Theorems.hex_32.hex_bd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0379
import Theorems.hex_72.hex_e1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0380
import Theorems.hex_2a.hex_42.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0381
import Theorems.hex_cc.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0382
import Theorems.hex_bb.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0383
import Theorems.hex_af.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0384
import Theorems.hex_6b.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0385
import Theorems.hex_84.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0386
import Theorems.hex_da.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0387
import Theorems.hex_57.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0388
import Theorems.hex_fe.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0389
import Theorems.hex_af.hex_c9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0390
import Theorems.hex_fb.hex_78.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0391
import Theorems.hex_0a.hex_2e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0392
import Theorems.hex_2a.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0393
import Theorems.hex_35.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0394
import Theorems.hex_03.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0395
import Theorems.hex_dd.hex_43.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0396
import Theorems.hex_30.hex_ee.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0397
import Theorems.hex_f4.hex_d6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0398
import Theorems.hex_8c.hex_c0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0399
import Theorems.hex_ac.hex_c4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0400

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51843500 <= b) (hhi : b < 51844000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51843750 : b < 51843750 then
    if h_51843620 : b < 51843620 then
      if h_51843560 : b < 51843560 then
        if h_51843530 : b < 51843530 then
          if h_51843510 : b < 51843510 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0351 b hb (by omega) (by omega)
          else
            if h_51843520 : b < 51843520 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0352 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0353 b hb (by omega) (by omega)
        else
          if h_51843540 : b < 51843540 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0354 b hb (by omega) (by omega)
          else
            if h_51843550 : b < 51843550 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0355 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0356 b hb (by omega) (by omega)
      else
        if h_51843590 : b < 51843590 then
          if h_51843570 : b < 51843570 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0357 b hb (by omega) (by omega)
          else
            if h_51843580 : b < 51843580 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0358 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0359 b hb (by omega) (by omega)
        else
          if h_51843600 : b < 51843600 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0360 b hb (by omega) (by omega)
          else
            if h_51843610 : b < 51843610 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0361 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0362 b hb (by omega) (by omega)
    else
      if h_51843680 : b < 51843680 then
        if h_51843650 : b < 51843650 then
          if h_51843630 : b < 51843630 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0363 b hb (by omega) (by omega)
          else
            if h_51843640 : b < 51843640 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0364 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0365 b hb (by omega) (by omega)
        else
          if h_51843660 : b < 51843660 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0366 b hb (by omega) (by omega)
          else
            if h_51843670 : b < 51843670 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0367 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0368 b hb (by omega) (by omega)
      else
        if h_51843710 : b < 51843710 then
          if h_51843690 : b < 51843690 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0369 b hb (by omega) (by omega)
          else
            if h_51843700 : b < 51843700 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0370 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0371 b hb (by omega) (by omega)
        else
          if h_51843730 : b < 51843730 then
            if h_51843720 : b < 51843720 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0372 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0373 b hb (by omega) (by omega)
          else
            if h_51843740 : b < 51843740 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0374 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0375 b hb (by omega) (by omega)
  else
    if h_51843870 : b < 51843870 then
      if h_51843810 : b < 51843810 then
        if h_51843780 : b < 51843780 then
          if h_51843760 : b < 51843760 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0376 b hb (by omega) (by omega)
          else
            if h_51843770 : b < 51843770 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0377 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0378 b hb (by omega) (by omega)
        else
          if h_51843790 : b < 51843790 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0379 b hb (by omega) (by omega)
          else
            if h_51843800 : b < 51843800 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0380 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0381 b hb (by omega) (by omega)
      else
        if h_51843840 : b < 51843840 then
          if h_51843820 : b < 51843820 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0382 b hb (by omega) (by omega)
          else
            if h_51843830 : b < 51843830 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0383 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0384 b hb (by omega) (by omega)
        else
          if h_51843850 : b < 51843850 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0385 b hb (by omega) (by omega)
          else
            if h_51843860 : b < 51843860 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0386 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0387 b hb (by omega) (by omega)
    else
      if h_51843930 : b < 51843930 then
        if h_51843900 : b < 51843900 then
          if h_51843880 : b < 51843880 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0388 b hb (by omega) (by omega)
          else
            if h_51843890 : b < 51843890 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0389 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0390 b hb (by omega) (by omega)
        else
          if h_51843910 : b < 51843910 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0391 b hb (by omega) (by omega)
          else
            if h_51843920 : b < 51843920 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0392 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0393 b hb (by omega) (by omega)
      else
        if h_51843960 : b < 51843960 then
          if h_51843940 : b < 51843940 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0394 b hb (by omega) (by omega)
          else
            if h_51843950 : b < 51843950 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0395 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0396 b hb (by omega) (by omega)
        else
          if h_51843980 : b < 51843980 then
            if h_51843970 : b < 51843970 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0397 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0398 b hb (by omega) (by omega)
          else
            if h_51843990 : b < 51843990 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0399 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0400 b hb (by omega) (by omega)
