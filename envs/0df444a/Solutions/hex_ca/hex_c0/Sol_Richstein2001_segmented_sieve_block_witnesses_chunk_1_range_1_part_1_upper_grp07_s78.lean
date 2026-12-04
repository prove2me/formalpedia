-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_s78
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-03T10:54:55.085787+00:00
-- url     : https://prove2.me/submissions/f8b8ced5-ca0d-4f54-843d-231e0ad59a6c

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_e2.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3851
import Theorems.hex_29.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3852
import Theorems.hex_25.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3853
import Theorems.hex_49.hex_33.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3854
import Theorems.hex_d8.hex_ea.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3855
import Theorems.hex_4c.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3856
import Theorems.hex_21.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3857
import Theorems.hex_12.hex_fc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3858
import Theorems.hex_46.hex_2c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3859
import Theorems.hex_c7.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3860
import Theorems.hex_5a.hex_66.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3861
import Theorems.hex_40.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3862
import Theorems.hex_9e.hex_88.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3863
import Theorems.hex_63.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3864
import Theorems.hex_cc.hex_98.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3865
import Theorems.hex_1c.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3866
import Theorems.hex_35.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3867
import Theorems.hex_60.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3868
import Theorems.hex_a9.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3869
import Theorems.hex_3d.hex_09.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3870
import Theorems.hex_2e.hex_23.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3871
import Theorems.hex_66.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3872
import Theorems.hex_00.hex_fb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3873
import Theorems.hex_60.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3874
import Theorems.hex_5e.hex_91.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3875
import Theorems.hex_5e.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3876
import Theorems.hex_bb.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3877
import Theorems.hex_2c.hex_a7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3878
import Theorems.hex_8f.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3879
import Theorems.hex_28.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3880
import Theorems.hex_89.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3881
import Theorems.hex_04.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3882
import Theorems.hex_ea.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3883
import Theorems.hex_66.hex_56.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3884
import Theorems.hex_46.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3885
import Theorems.hex_9e.hex_7c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3886
import Theorems.hex_8b.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3887
import Theorems.hex_c0.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3888
import Theorems.hex_c8.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3889
import Theorems.hex_aa.hex_e1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3890
import Theorems.hex_7b.hex_a6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3891
import Theorems.hex_33.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3892
import Theorems.hex_f5.hex_6b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3893
import Theorems.hex_a3.hex_fb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3894
import Theorems.hex_aa.hex_9f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3895
import Theorems.hex_bf.hex_c6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3896
import Theorems.hex_f3.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3897
import Theorems.hex_84.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3898
import Theorems.hex_37.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3899
import Theorems.hex_9e.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3900

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_s78` (blocks [50345500, 50346000)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50345500 <= b) (hhi : b < 50346000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 50345750 with h24 | h24
  · rcases Nat.lt_or_ge b 50345630 with h12 | h12
    · rcases Nat.lt_or_ge b 50345570 with h6 | h6
      · rcases Nat.lt_or_ge b 50345540 with h3 | h3
        · rcases Nat.lt_or_ge b 50345520 with h1 | h1
          · rcases Nat.lt_or_ge b 50345510 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3851 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3852 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 50345530 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3853 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3854 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50345560 with h5 | h5
          · rcases Nat.lt_or_ge b 50345550 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3855 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3856 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3857 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50345600 with h9 | h9
        · rcases Nat.lt_or_ge b 50345590 with h8 | h8
          · rcases Nat.lt_or_ge b 50345580 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3858 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3859 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3860 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50345620 with h11 | h11
          · rcases Nat.lt_or_ge b 50345610 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3861 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3862 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3863 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50345690 with h18 | h18
      · rcases Nat.lt_or_ge b 50345660 with h15 | h15
        · rcases Nat.lt_or_ge b 50345650 with h14 | h14
          · rcases Nat.lt_or_ge b 50345640 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3864 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3865 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3866 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50345680 with h17 | h17
          · rcases Nat.lt_or_ge b 50345670 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3867 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3868 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3869 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50345720 with h21 | h21
        · rcases Nat.lt_or_ge b 50345710 with h20 | h20
          · rcases Nat.lt_or_ge b 50345700 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3870 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3871 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3872 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50345740 with h23 | h23
          · rcases Nat.lt_or_ge b 50345730 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3873 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3874 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3875 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 50345880 with h37 | h37
    · rcases Nat.lt_or_ge b 50345820 with h31 | h31
      · rcases Nat.lt_or_ge b 50345790 with h28 | h28
        · rcases Nat.lt_or_ge b 50345770 with h26 | h26
          · rcases Nat.lt_or_ge b 50345760 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3876 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3877 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 50345780 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3878 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3879 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50345810 with h30 | h30
          · rcases Nat.lt_or_ge b 50345800 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3880 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3881 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3882 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50345850 with h34 | h34
        · rcases Nat.lt_or_ge b 50345840 with h33 | h33
          · rcases Nat.lt_or_ge b 50345830 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3883 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3884 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3885 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50345870 with h36 | h36
          · rcases Nat.lt_or_ge b 50345860 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3886 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3887 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3888 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50345940 with h43 | h43
      · rcases Nat.lt_or_ge b 50345910 with h40 | h40
        · rcases Nat.lt_or_ge b 50345900 with h39 | h39
          · rcases Nat.lt_or_ge b 50345890 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3889 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3890 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3891 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50345930 with h42 | h42
          · rcases Nat.lt_or_ge b 50345920 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3892 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3893 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3894 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50345970 with h46 | h46
        · rcases Nat.lt_or_ge b 50345960 with h45 | h45
          · rcases Nat.lt_or_ge b 50345950 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3895 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3896 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3897 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50345990 with h48 | h48
          · rcases Nat.lt_or_ge b 50345980 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3898 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3899 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k3900 b hb (by omega) (by omega)
