-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_s76
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:04:29.250332+00:00
-- url     : https://prove2.me/submissions/b2f07d6d-0661-416a-9492-9bedcc130d4b

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_30.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3751
import Theorems.hex_c8.hex_f4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3752
import Theorems.hex_e6.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3753
import Theorems.hex_a2.hex_78.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3754
import Theorems.hex_3d.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3755
import Theorems.hex_2f.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3756
import Theorems.hex_a9.hex_f4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3757
import Theorems.hex_c4.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3758
import Theorems.hex_6f.hex_07.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3759
import Theorems.hex_cb.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3760
import Theorems.hex_0d.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3761
import Theorems.hex_41.hex_41.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3762
import Theorems.hex_6c.hex_80.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3763
import Theorems.hex_df.hex_ec.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3764
import Theorems.hex_f6.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3765
import Theorems.hex_27.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3766
import Theorems.hex_9c.hex_f6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3767
import Theorems.hex_91.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3768
import Theorems.hex_3f.hex_da.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3769
import Theorems.hex_75.hex_3e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3770
import Theorems.hex_66.hex_f4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3771
import Theorems.hex_ac.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3772
import Theorems.hex_f3.hex_2b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3773
import Theorems.hex_57.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3774
import Theorems.hex_a9.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3775
import Theorems.hex_8d.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3776
import Theorems.hex_4e.hex_7b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3777
import Theorems.hex_35.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3778
import Theorems.hex_91.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3779
import Theorems.hex_ca.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3780
import Theorems.hex_10.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3781
import Theorems.hex_04.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3782
import Theorems.hex_0b.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3783
import Theorems.hex_2f.hex_70.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3784
import Theorems.hex_d4.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3785
import Theorems.hex_38.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3786
import Theorems.hex_9d.hex_e6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3787
import Theorems.hex_cc.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3788
import Theorems.hex_5e.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3789
import Theorems.hex_24.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3790
import Theorems.hex_6a.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3791
import Theorems.hex_54.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3792
import Theorems.hex_8b.hex_d0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3793
import Theorems.hex_aa.hex_ee.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3794
import Theorems.hex_6d.hex_00.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3795
import Theorems.hex_39.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3796
import Theorems.hex_4d.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3797
import Theorems.hex_4e.hex_ab.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3798
import Theorems.hex_64.hex_63.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3799
import Theorems.hex_1d.hex_85.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3800

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51837500 <= b) (hhi : b < 51838000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51837750 : b < 51837750 then
    if h_51837620 : b < 51837620 then
      if h_51837560 : b < 51837560 then
        if h_51837530 : b < 51837530 then
          if h_51837510 : b < 51837510 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3751 b hb (by omega) (by omega)
          else
            if h_51837520 : b < 51837520 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3752 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3753 b hb (by omega) (by omega)
        else
          if h_51837540 : b < 51837540 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3754 b hb (by omega) (by omega)
          else
            if h_51837550 : b < 51837550 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3755 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3756 b hb (by omega) (by omega)
      else
        if h_51837590 : b < 51837590 then
          if h_51837570 : b < 51837570 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3757 b hb (by omega) (by omega)
          else
            if h_51837580 : b < 51837580 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3758 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3759 b hb (by omega) (by omega)
        else
          if h_51837600 : b < 51837600 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3760 b hb (by omega) (by omega)
          else
            if h_51837610 : b < 51837610 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3761 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3762 b hb (by omega) (by omega)
    else
      if h_51837680 : b < 51837680 then
        if h_51837650 : b < 51837650 then
          if h_51837630 : b < 51837630 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3763 b hb (by omega) (by omega)
          else
            if h_51837640 : b < 51837640 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3764 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3765 b hb (by omega) (by omega)
        else
          if h_51837660 : b < 51837660 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3766 b hb (by omega) (by omega)
          else
            if h_51837670 : b < 51837670 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3767 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3768 b hb (by omega) (by omega)
      else
        if h_51837710 : b < 51837710 then
          if h_51837690 : b < 51837690 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3769 b hb (by omega) (by omega)
          else
            if h_51837700 : b < 51837700 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3770 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3771 b hb (by omega) (by omega)
        else
          if h_51837730 : b < 51837730 then
            if h_51837720 : b < 51837720 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3772 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3773 b hb (by omega) (by omega)
          else
            if h_51837740 : b < 51837740 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3774 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3775 b hb (by omega) (by omega)
  else
    if h_51837870 : b < 51837870 then
      if h_51837810 : b < 51837810 then
        if h_51837780 : b < 51837780 then
          if h_51837760 : b < 51837760 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3776 b hb (by omega) (by omega)
          else
            if h_51837770 : b < 51837770 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3777 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3778 b hb (by omega) (by omega)
        else
          if h_51837790 : b < 51837790 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3779 b hb (by omega) (by omega)
          else
            if h_51837800 : b < 51837800 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3780 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3781 b hb (by omega) (by omega)
      else
        if h_51837840 : b < 51837840 then
          if h_51837820 : b < 51837820 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3782 b hb (by omega) (by omega)
          else
            if h_51837830 : b < 51837830 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3783 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3784 b hb (by omega) (by omega)
        else
          if h_51837850 : b < 51837850 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3785 b hb (by omega) (by omega)
          else
            if h_51837860 : b < 51837860 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3786 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3787 b hb (by omega) (by omega)
    else
      if h_51837930 : b < 51837930 then
        if h_51837900 : b < 51837900 then
          if h_51837880 : b < 51837880 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3788 b hb (by omega) (by omega)
          else
            if h_51837890 : b < 51837890 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3789 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3790 b hb (by omega) (by omega)
        else
          if h_51837910 : b < 51837910 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3791 b hb (by omega) (by omega)
          else
            if h_51837920 : b < 51837920 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3792 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3793 b hb (by omega) (by omega)
      else
        if h_51837960 : b < 51837960 then
          if h_51837940 : b < 51837940 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3794 b hb (by omega) (by omega)
          else
            if h_51837950 : b < 51837950 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3795 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3796 b hb (by omega) (by omega)
        else
          if h_51837980 : b < 51837980 then
            if h_51837970 : b < 51837970 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3797 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3798 b hb (by omega) (by omega)
          else
            if h_51837990 : b < 51837990 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3799 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3800 b hb (by omega) (by omega)
