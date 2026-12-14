-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_s73
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T15:50:37.153714+00:00
-- url     : https://prove2.me/submissions/2fe95d44-0390-4de2-ad10-c6470b74a734

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_b5.hex_18.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3601
import Theorems.hex_6a.hex_a7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3602
import Theorems.hex_56.hex_50.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3603
import Theorems.hex_80.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3604
import Theorems.hex_12.hex_ef.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3605
import Theorems.hex_12.hex_48.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3606
import Theorems.hex_65.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3607
import Theorems.hex_dc.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3608
import Theorems.hex_e2.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3609
import Theorems.hex_6e.hex_56.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3610
import Theorems.hex_40.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3611
import Theorems.hex_11.hex_08.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3612
import Theorems.hex_b0.hex_39.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3613
import Theorems.hex_9b.hex_e1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3614
import Theorems.hex_78.hex_c5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3615
import Theorems.hex_72.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3616
import Theorems.hex_25.hex_07.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3617
import Theorems.hex_99.hex_70.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3618
import Theorems.hex_7d.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3619
import Theorems.hex_89.hex_a3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3620
import Theorems.hex_ef.hex_a4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3621
import Theorems.hex_1e.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3622
import Theorems.hex_33.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3623
import Theorems.hex_ea.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3624
import Theorems.hex_c0.hex_ef.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3625
import Theorems.hex_1e.hex_38.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3626
import Theorems.hex_87.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3627
import Theorems.hex_80.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3628
import Theorems.hex_03.hex_5a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3629
import Theorems.hex_74.hex_63.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3630
import Theorems.hex_03.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3631
import Theorems.hex_71.hex_03.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3632
import Theorems.hex_96.hex_11.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3633
import Theorems.hex_da.hex_22.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3634
import Theorems.hex_fb.hex_46.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3635
import Theorems.hex_72.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3636
import Theorems.hex_46.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3637
import Theorems.hex_c2.hex_f6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3638
import Theorems.hex_47.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3639
import Theorems.hex_a5.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3640
import Theorems.hex_1c.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3641
import Theorems.hex_10.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3642
import Theorems.hex_54.hex_a3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3643
import Theorems.hex_34.hex_8e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3644
import Theorems.hex_98.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3645
import Theorems.hex_34.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3646
import Theorems.hex_ab.hex_ae.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3647
import Theorems.hex_88.hex_48.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3648
import Theorems.hex_50.hex_38.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3649
import Theorems.hex_31.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3650

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51036000 <= b) (hhi : b < 51036500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51036250 : b < 51036250 then
    if h_51036120 : b < 51036120 then
      if h_51036060 : b < 51036060 then
        if h_51036030 : b < 51036030 then
          if h_51036010 : b < 51036010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3601 b hb (by omega) (by omega)
          else
            if h_51036020 : b < 51036020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3602 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3603 b hb (by omega) (by omega)
        else
          if h_51036040 : b < 51036040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3604 b hb (by omega) (by omega)
          else
            if h_51036050 : b < 51036050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3605 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3606 b hb (by omega) (by omega)
      else
        if h_51036090 : b < 51036090 then
          if h_51036070 : b < 51036070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3607 b hb (by omega) (by omega)
          else
            if h_51036080 : b < 51036080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3608 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3609 b hb (by omega) (by omega)
        else
          if h_51036100 : b < 51036100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3610 b hb (by omega) (by omega)
          else
            if h_51036110 : b < 51036110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3611 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3612 b hb (by omega) (by omega)
    else
      if h_51036180 : b < 51036180 then
        if h_51036150 : b < 51036150 then
          if h_51036130 : b < 51036130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3613 b hb (by omega) (by omega)
          else
            if h_51036140 : b < 51036140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3614 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3615 b hb (by omega) (by omega)
        else
          if h_51036160 : b < 51036160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3616 b hb (by omega) (by omega)
          else
            if h_51036170 : b < 51036170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3617 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3618 b hb (by omega) (by omega)
      else
        if h_51036210 : b < 51036210 then
          if h_51036190 : b < 51036190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3619 b hb (by omega) (by omega)
          else
            if h_51036200 : b < 51036200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3620 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3621 b hb (by omega) (by omega)
        else
          if h_51036230 : b < 51036230 then
            if h_51036220 : b < 51036220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3622 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3623 b hb (by omega) (by omega)
          else
            if h_51036240 : b < 51036240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3624 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3625 b hb (by omega) (by omega)
  else
    if h_51036370 : b < 51036370 then
      if h_51036310 : b < 51036310 then
        if h_51036280 : b < 51036280 then
          if h_51036260 : b < 51036260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3626 b hb (by omega) (by omega)
          else
            if h_51036270 : b < 51036270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3627 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3628 b hb (by omega) (by omega)
        else
          if h_51036290 : b < 51036290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3629 b hb (by omega) (by omega)
          else
            if h_51036300 : b < 51036300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3630 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3631 b hb (by omega) (by omega)
      else
        if h_51036340 : b < 51036340 then
          if h_51036320 : b < 51036320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3632 b hb (by omega) (by omega)
          else
            if h_51036330 : b < 51036330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3633 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3634 b hb (by omega) (by omega)
        else
          if h_51036350 : b < 51036350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3635 b hb (by omega) (by omega)
          else
            if h_51036360 : b < 51036360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3636 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3637 b hb (by omega) (by omega)
    else
      if h_51036430 : b < 51036430 then
        if h_51036400 : b < 51036400 then
          if h_51036380 : b < 51036380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3638 b hb (by omega) (by omega)
          else
            if h_51036390 : b < 51036390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3639 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3640 b hb (by omega) (by omega)
        else
          if h_51036410 : b < 51036410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3641 b hb (by omega) (by omega)
          else
            if h_51036420 : b < 51036420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3642 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3643 b hb (by omega) (by omega)
      else
        if h_51036460 : b < 51036460 then
          if h_51036440 : b < 51036440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3644 b hb (by omega) (by omega)
          else
            if h_51036450 : b < 51036450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3645 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3646 b hb (by omega) (by omega)
        else
          if h_51036480 : b < 51036480 then
            if h_51036470 : b < 51036470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3647 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3648 b hb (by omega) (by omega)
          else
            if h_51036490 : b < 51036490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3649 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3650 b hb (by omega) (by omega)
