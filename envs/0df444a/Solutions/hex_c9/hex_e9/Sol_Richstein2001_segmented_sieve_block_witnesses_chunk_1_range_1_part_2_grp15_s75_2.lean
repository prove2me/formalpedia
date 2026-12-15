-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s75
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T04:28:08.216346+00:00
-- url     : https://prove2.me/submissions/5e175343-1bde-44c1-bdb4-d7b2472fa412

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_de.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3701
import Theorems.hex_a6.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3702
import Theorems.hex_72.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3703
import Theorems.hex_ae.hex_cd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3704
import Theorems.hex_94.hex_cd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3705
import Theorems.hex_34.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3706
import Theorems.hex_96.hex_2c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3707
import Theorems.hex_a7.hex_c4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3708
import Theorems.hex_4d.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3709
import Theorems.hex_8b.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3710
import Theorems.hex_29.hex_bf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3711
import Theorems.hex_5e.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3712
import Theorems.hex_2c.hex_49.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3713
import Theorems.hex_65.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3714
import Theorems.hex_d5.hex_ee.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3715
import Theorems.hex_36.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3716
import Theorems.hex_1f.hex_bf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3717
import Theorems.hex_e0.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3718
import Theorems.hex_3b.hex_0a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3719
import Theorems.hex_53.hex_02.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3720
import Theorems.hex_b1.hex_30.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3721
import Theorems.hex_73.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3722
import Theorems.hex_e6.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3723
import Theorems.hex_18.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3724
import Theorems.hex_82.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3725
import Theorems.hex_cc.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3726
import Theorems.hex_56.hex_41.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3727
import Theorems.hex_7a.hex_4d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3728
import Theorems.hex_98.hex_e9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3729
import Theorems.hex_9a.hex_bf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3730
import Theorems.hex_13.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3731
import Theorems.hex_70.hex_3b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3732
import Theorems.hex_47.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3733
import Theorems.hex_5b.hex_3b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3734
import Theorems.hex_c4.hex_47.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3735
import Theorems.hex_63.hex_70.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3736
import Theorems.hex_dd.hex_41.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3737
import Theorems.hex_e4.hex_c4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3738
import Theorems.hex_ad.hex_22.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3739
import Theorems.hex_57.hex_da.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3740
import Theorems.hex_1b.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3741
import Theorems.hex_68.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3742
import Theorems.hex_31.hex_5b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3743
import Theorems.hex_28.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3744
import Theorems.hex_8c.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3745
import Theorems.hex_31.hex_21.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3746
import Theorems.hex_36.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3747
import Theorems.hex_7a.hex_62.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3748
import Theorems.hex_0b.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3749
import Theorems.hex_10.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3750

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51597000 <= b) (hhi : b < 51597500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51597250 : b < 51597250 then
    if h_51597120 : b < 51597120 then
      if h_51597060 : b < 51597060 then
        if h_51597030 : b < 51597030 then
          if h_51597010 : b < 51597010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3701 b hb (by omega) (by omega)
          else
            if h_51597020 : b < 51597020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3702 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3703 b hb (by omega) (by omega)
        else
          if h_51597040 : b < 51597040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3704 b hb (by omega) (by omega)
          else
            if h_51597050 : b < 51597050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3705 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3706 b hb (by omega) (by omega)
      else
        if h_51597090 : b < 51597090 then
          if h_51597070 : b < 51597070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3707 b hb (by omega) (by omega)
          else
            if h_51597080 : b < 51597080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3708 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3709 b hb (by omega) (by omega)
        else
          if h_51597100 : b < 51597100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3710 b hb (by omega) (by omega)
          else
            if h_51597110 : b < 51597110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3711 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3712 b hb (by omega) (by omega)
    else
      if h_51597180 : b < 51597180 then
        if h_51597150 : b < 51597150 then
          if h_51597130 : b < 51597130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3713 b hb (by omega) (by omega)
          else
            if h_51597140 : b < 51597140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3714 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3715 b hb (by omega) (by omega)
        else
          if h_51597160 : b < 51597160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3716 b hb (by omega) (by omega)
          else
            if h_51597170 : b < 51597170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3717 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3718 b hb (by omega) (by omega)
      else
        if h_51597210 : b < 51597210 then
          if h_51597190 : b < 51597190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3719 b hb (by omega) (by omega)
          else
            if h_51597200 : b < 51597200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3720 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3721 b hb (by omega) (by omega)
        else
          if h_51597230 : b < 51597230 then
            if h_51597220 : b < 51597220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3722 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3723 b hb (by omega) (by omega)
          else
            if h_51597240 : b < 51597240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3724 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3725 b hb (by omega) (by omega)
  else
    if h_51597370 : b < 51597370 then
      if h_51597310 : b < 51597310 then
        if h_51597280 : b < 51597280 then
          if h_51597260 : b < 51597260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3726 b hb (by omega) (by omega)
          else
            if h_51597270 : b < 51597270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3727 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3728 b hb (by omega) (by omega)
        else
          if h_51597290 : b < 51597290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3729 b hb (by omega) (by omega)
          else
            if h_51597300 : b < 51597300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3730 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3731 b hb (by omega) (by omega)
      else
        if h_51597340 : b < 51597340 then
          if h_51597320 : b < 51597320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3732 b hb (by omega) (by omega)
          else
            if h_51597330 : b < 51597330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3733 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3734 b hb (by omega) (by omega)
        else
          if h_51597350 : b < 51597350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3735 b hb (by omega) (by omega)
          else
            if h_51597360 : b < 51597360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3736 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3737 b hb (by omega) (by omega)
    else
      if h_51597430 : b < 51597430 then
        if h_51597400 : b < 51597400 then
          if h_51597380 : b < 51597380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3738 b hb (by omega) (by omega)
          else
            if h_51597390 : b < 51597390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3739 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3740 b hb (by omega) (by omega)
        else
          if h_51597410 : b < 51597410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3741 b hb (by omega) (by omega)
          else
            if h_51597420 : b < 51597420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3742 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3743 b hb (by omega) (by omega)
      else
        if h_51597460 : b < 51597460 then
          if h_51597440 : b < 51597440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3744 b hb (by omega) (by omega)
          else
            if h_51597450 : b < 51597450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3745 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3746 b hb (by omega) (by omega)
        else
          if h_51597480 : b < 51597480 then
            if h_51597470 : b < 51597470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3747 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3748 b hb (by omega) (by omega)
          else
            if h_51597490 : b < 51597490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3749 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3750 b hb (by omega) (by omega)
