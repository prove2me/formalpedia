-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_s10
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T16:03:09.538549+00:00
-- url     : https://prove2.me/submissions/d51fc908-6117-4c9a-921a-d0de4a0b80d9

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_dc.hex_07.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0451
import Theorems.hex_46.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0452
import Theorems.hex_93.hex_09.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0453
import Theorems.hex_ed.hex_1b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0454
import Theorems.hex_fe.hex_1b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0455
import Theorems.hex_fa.hex_94.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0456
import Theorems.hex_eb.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0457
import Theorems.hex_ef.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0458
import Theorems.hex_a6.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0459
import Theorems.hex_a4.hex_bd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0460
import Theorems.hex_26.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0461
import Theorems.hex_d8.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0462
import Theorems.hex_ee.hex_f8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0463
import Theorems.hex_96.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0464
import Theorems.hex_48.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0465
import Theorems.hex_34.hex_91.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0466
import Theorems.hex_b2.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0467
import Theorems.hex_12.hex_c0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0468
import Theorems.hex_3c.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0469
import Theorems.hex_2e.hex_f6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0470
import Theorems.hex_e1.hex_07.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0471
import Theorems.hex_98.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0472
import Theorems.hex_be.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0473
import Theorems.hex_a4.hex_3e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0474
import Theorems.hex_99.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0475
import Theorems.hex_0a.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0476
import Theorems.hex_48.hex_6a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0477
import Theorems.hex_8e.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0478
import Theorems.hex_61.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0479
import Theorems.hex_cc.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0480
import Theorems.hex_07.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0481
import Theorems.hex_0d.hex_85.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0482
import Theorems.hex_1a.hex_d0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0483
import Theorems.hex_da.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0484
import Theorems.hex_72.hex_34.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0485
import Theorems.hex_f4.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0486
import Theorems.hex_0c.hex_78.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0487
import Theorems.hex_40.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0488
import Theorems.hex_bd.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0489
import Theorems.hex_a2.hex_26.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0490
import Theorems.hex_89.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0491
import Theorems.hex_ff.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0492
import Theorems.hex_3a.hex_e7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0493
import Theorems.hex_ef.hex_42.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0494
import Theorems.hex_51.hex_27.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0495
import Theorems.hex_46.hex_df.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0496
import Theorems.hex_83.hex_7c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0497
import Theorems.hex_fe.hex_2b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0498
import Theorems.hex_e7.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0499
import Theorems.hex_4f.hex_6b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0500

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51164500 <= b) (hhi : b < 51165000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51164750 : b < 51164750 then
    if h_51164620 : b < 51164620 then
      if h_51164560 : b < 51164560 then
        if h_51164530 : b < 51164530 then
          if h_51164510 : b < 51164510 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0451 b hb (by omega) (by omega)
          else
            if h_51164520 : b < 51164520 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0452 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0453 b hb (by omega) (by omega)
        else
          if h_51164540 : b < 51164540 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0454 b hb (by omega) (by omega)
          else
            if h_51164550 : b < 51164550 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0455 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0456 b hb (by omega) (by omega)
      else
        if h_51164590 : b < 51164590 then
          if h_51164570 : b < 51164570 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0457 b hb (by omega) (by omega)
          else
            if h_51164580 : b < 51164580 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0458 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0459 b hb (by omega) (by omega)
        else
          if h_51164600 : b < 51164600 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0460 b hb (by omega) (by omega)
          else
            if h_51164610 : b < 51164610 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0461 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0462 b hb (by omega) (by omega)
    else
      if h_51164680 : b < 51164680 then
        if h_51164650 : b < 51164650 then
          if h_51164630 : b < 51164630 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0463 b hb (by omega) (by omega)
          else
            if h_51164640 : b < 51164640 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0464 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0465 b hb (by omega) (by omega)
        else
          if h_51164660 : b < 51164660 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0466 b hb (by omega) (by omega)
          else
            if h_51164670 : b < 51164670 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0467 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0468 b hb (by omega) (by omega)
      else
        if h_51164710 : b < 51164710 then
          if h_51164690 : b < 51164690 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0469 b hb (by omega) (by omega)
          else
            if h_51164700 : b < 51164700 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0470 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0471 b hb (by omega) (by omega)
        else
          if h_51164730 : b < 51164730 then
            if h_51164720 : b < 51164720 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0472 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0473 b hb (by omega) (by omega)
          else
            if h_51164740 : b < 51164740 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0474 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0475 b hb (by omega) (by omega)
  else
    if h_51164870 : b < 51164870 then
      if h_51164810 : b < 51164810 then
        if h_51164780 : b < 51164780 then
          if h_51164760 : b < 51164760 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0476 b hb (by omega) (by omega)
          else
            if h_51164770 : b < 51164770 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0477 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0478 b hb (by omega) (by omega)
        else
          if h_51164790 : b < 51164790 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0479 b hb (by omega) (by omega)
          else
            if h_51164800 : b < 51164800 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0480 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0481 b hb (by omega) (by omega)
      else
        if h_51164840 : b < 51164840 then
          if h_51164820 : b < 51164820 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0482 b hb (by omega) (by omega)
          else
            if h_51164830 : b < 51164830 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0483 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0484 b hb (by omega) (by omega)
        else
          if h_51164850 : b < 51164850 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0485 b hb (by omega) (by omega)
          else
            if h_51164860 : b < 51164860 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0486 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0487 b hb (by omega) (by omega)
    else
      if h_51164930 : b < 51164930 then
        if h_51164900 : b < 51164900 then
          if h_51164880 : b < 51164880 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0488 b hb (by omega) (by omega)
          else
            if h_51164890 : b < 51164890 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0489 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0490 b hb (by omega) (by omega)
        else
          if h_51164910 : b < 51164910 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0491 b hb (by omega) (by omega)
          else
            if h_51164920 : b < 51164920 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0492 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0493 b hb (by omega) (by omega)
      else
        if h_51164960 : b < 51164960 then
          if h_51164940 : b < 51164940 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0494 b hb (by omega) (by omega)
          else
            if h_51164950 : b < 51164950 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0495 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0496 b hb (by omega) (by omega)
        else
          if h_51164980 : b < 51164980 then
            if h_51164970 : b < 51164970 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0497 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0498 b hb (by omega) (by omega)
          else
            if h_51164990 : b < 51164990 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0499 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k0500 b hb (by omega) (by omega)
