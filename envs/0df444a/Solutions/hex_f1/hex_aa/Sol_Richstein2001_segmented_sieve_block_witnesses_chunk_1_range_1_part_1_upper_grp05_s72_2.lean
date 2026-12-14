-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_s72
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T16:03:18.678696+00:00
-- url     : https://prove2.me/submissions/5af542fc-7530-41be-bc94-bbd3b0fd125f

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_69.hex_98.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3551
import Theorems.hex_25.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3552
import Theorems.hex_c1.hex_7b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3553
import Theorems.hex_7f.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3554
import Theorems.hex_76.hex_29.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3555
import Theorems.hex_70.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3556
import Theorems.hex_31.hex_f1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3557
import Theorems.hex_e0.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3558
import Theorems.hex_aa.hex_c4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3559
import Theorems.hex_e1.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3560
import Theorems.hex_55.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3561
import Theorems.hex_aa.hex_eb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3562
import Theorems.hex_82.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3563
import Theorems.hex_9b.hex_21.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3564
import Theorems.hex_e3.hex_a7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3565
import Theorems.hex_3e.hex_03.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3566
import Theorems.hex_5e.hex_f6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3567
import Theorems.hex_87.hex_6a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3568
import Theorems.hex_f0.hex_0e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3569
import Theorems.hex_99.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3570
import Theorems.hex_cd.hex_f4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3571
import Theorems.hex_9f.hex_60.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3572
import Theorems.hex_88.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3573
import Theorems.hex_39.hex_ca.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3574
import Theorems.hex_9a.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3575
import Theorems.hex_11.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3576
import Theorems.hex_21.hex_6d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3577
import Theorems.hex_1a.hex_29.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3578
import Theorems.hex_79.hex_85.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3579
import Theorems.hex_32.hex_e6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3580
import Theorems.hex_43.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3581
import Theorems.hex_d7.hex_6d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3582
import Theorems.hex_8e.hex_6b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3583
import Theorems.hex_59.hex_22.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3584
import Theorems.hex_06.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3585
import Theorems.hex_fa.hex_df.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3586
import Theorems.hex_3a.hex_80.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3587
import Theorems.hex_af.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3588
import Theorems.hex_69.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3589
import Theorems.hex_59.hex_26.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3590
import Theorems.hex_c6.hex_7e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3591
import Theorems.hex_4c.hex_58.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3592
import Theorems.hex_c6.hex_e9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3593
import Theorems.hex_d4.hex_9c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3594
import Theorems.hex_eb.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3595
import Theorems.hex_9d.hex_17.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3596
import Theorems.hex_ee.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3597
import Theorems.hex_7d.hex_5e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3598
import Theorems.hex_8c.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3599
import Theorems.hex_7e.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3600

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50243500 <= b) (hhi : b < 50244000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_50243750 : b < 50243750 then
    if h_50243620 : b < 50243620 then
      if h_50243560 : b < 50243560 then
        if h_50243530 : b < 50243530 then
          if h_50243510 : b < 50243510 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3551 b hb (by omega) (by omega)
          else
            if h_50243520 : b < 50243520 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3552 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3553 b hb (by omega) (by omega)
        else
          if h_50243540 : b < 50243540 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3554 b hb (by omega) (by omega)
          else
            if h_50243550 : b < 50243550 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3555 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3556 b hb (by omega) (by omega)
      else
        if h_50243590 : b < 50243590 then
          if h_50243570 : b < 50243570 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3557 b hb (by omega) (by omega)
          else
            if h_50243580 : b < 50243580 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3558 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3559 b hb (by omega) (by omega)
        else
          if h_50243600 : b < 50243600 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3560 b hb (by omega) (by omega)
          else
            if h_50243610 : b < 50243610 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3561 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3562 b hb (by omega) (by omega)
    else
      if h_50243680 : b < 50243680 then
        if h_50243650 : b < 50243650 then
          if h_50243630 : b < 50243630 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3563 b hb (by omega) (by omega)
          else
            if h_50243640 : b < 50243640 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3564 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3565 b hb (by omega) (by omega)
        else
          if h_50243660 : b < 50243660 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3566 b hb (by omega) (by omega)
          else
            if h_50243670 : b < 50243670 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3567 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3568 b hb (by omega) (by omega)
      else
        if h_50243710 : b < 50243710 then
          if h_50243690 : b < 50243690 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3569 b hb (by omega) (by omega)
          else
            if h_50243700 : b < 50243700 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3570 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3571 b hb (by omega) (by omega)
        else
          if h_50243730 : b < 50243730 then
            if h_50243720 : b < 50243720 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3572 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3573 b hb (by omega) (by omega)
          else
            if h_50243740 : b < 50243740 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3574 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3575 b hb (by omega) (by omega)
  else
    if h_50243870 : b < 50243870 then
      if h_50243810 : b < 50243810 then
        if h_50243780 : b < 50243780 then
          if h_50243760 : b < 50243760 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3576 b hb (by omega) (by omega)
          else
            if h_50243770 : b < 50243770 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3577 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3578 b hb (by omega) (by omega)
        else
          if h_50243790 : b < 50243790 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3579 b hb (by omega) (by omega)
          else
            if h_50243800 : b < 50243800 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3580 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3581 b hb (by omega) (by omega)
      else
        if h_50243840 : b < 50243840 then
          if h_50243820 : b < 50243820 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3582 b hb (by omega) (by omega)
          else
            if h_50243830 : b < 50243830 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3583 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3584 b hb (by omega) (by omega)
        else
          if h_50243850 : b < 50243850 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3585 b hb (by omega) (by omega)
          else
            if h_50243860 : b < 50243860 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3586 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3587 b hb (by omega) (by omega)
    else
      if h_50243930 : b < 50243930 then
        if h_50243900 : b < 50243900 then
          if h_50243880 : b < 50243880 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3588 b hb (by omega) (by omega)
          else
            if h_50243890 : b < 50243890 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3589 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3590 b hb (by omega) (by omega)
        else
          if h_50243910 : b < 50243910 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3591 b hb (by omega) (by omega)
          else
            if h_50243920 : b < 50243920 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3592 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3593 b hb (by omega) (by omega)
      else
        if h_50243960 : b < 50243960 then
          if h_50243940 : b < 50243940 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3594 b hb (by omega) (by omega)
          else
            if h_50243950 : b < 50243950 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3595 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3596 b hb (by omega) (by omega)
        else
          if h_50243980 : b < 50243980 then
            if h_50243970 : b < 50243970 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3597 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3598 b hb (by omega) (by omega)
          else
            if h_50243990 : b < 50243990 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3599 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3600 b hb (by omega) (by omega)
