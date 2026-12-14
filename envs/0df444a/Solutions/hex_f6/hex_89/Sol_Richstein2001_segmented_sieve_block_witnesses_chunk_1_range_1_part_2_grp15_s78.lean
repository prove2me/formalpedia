-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s78
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-14T08:20:05.862115+00:00
-- url     : https://prove2.me/submissions/d52bf7d1-e672-4c6e-9a38-e3ace477fd7c

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_d7.hex_56.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3851
import Theorems.hex_c7.hex_a4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3852
import Theorems.hex_48.hex_e1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3853
import Theorems.hex_45.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3854
import Theorems.hex_2c.hex_7c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3855
import Theorems.hex_9f.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3856
import Theorems.hex_ba.hex_a4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3857
import Theorems.hex_91.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3858
import Theorems.hex_f0.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3859
import Theorems.hex_a2.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3860
import Theorems.hex_ba.hex_94.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3861
import Theorems.hex_5a.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3862
import Theorems.hex_34.hex_bf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3863
import Theorems.hex_e7.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3864
import Theorems.hex_ff.hex_5a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3865
import Theorems.hex_72.hex_2e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3866
import Theorems.hex_40.hex_5e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3867
import Theorems.hex_5e.hex_a7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3868
import Theorems.hex_e7.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3869
import Theorems.hex_b4.hex_5b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3870
import Theorems.hex_59.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3871
import Theorems.hex_e6.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3872
import Theorems.hex_5d.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3873
import Theorems.hex_ae.hex_4c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3874
import Theorems.hex_97.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3875
import Theorems.hex_ce.hex_e6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3876
import Theorems.hex_e6.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3877
import Theorems.hex_87.hex_03.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3878
import Theorems.hex_87.hex_da.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3879
import Theorems.hex_18.hex_4d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3880
import Theorems.hex_4b.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3881
import Theorems.hex_e3.hex_3b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3882
import Theorems.hex_99.hex_a7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3883
import Theorems.hex_c2.hex_34.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3884
import Theorems.hex_17.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3885
import Theorems.hex_6a.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3886
import Theorems.hex_0a.hex_92.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3887
import Theorems.hex_25.hex_14.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3888
import Theorems.hex_d3.hex_85.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3889
import Theorems.hex_f5.hex_3d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3890
import Theorems.hex_f1.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3891
import Theorems.hex_9b.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3892
import Theorems.hex_c7.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3893
import Theorems.hex_10.hex_c0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3894
import Theorems.hex_6d.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3895
import Theorems.hex_3b.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3896
import Theorems.hex_a0.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3897
import Theorems.hex_a6.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3898
import Theorems.hex_ed.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3899
import Theorems.hex_42.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3900

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s78` (blocks [51598500, 51599000)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51598500 <= b) (hhi : b < 51599000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 51598750 with h24 | h24
  · rcases Nat.lt_or_ge b 51598630 with h12 | h12
    · rcases Nat.lt_or_ge b 51598570 with h6 | h6
      · rcases Nat.lt_or_ge b 51598540 with h3 | h3
        · rcases Nat.lt_or_ge b 51598520 with h1 | h1
          · rcases Nat.lt_or_ge b 51598510 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3851 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3852 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51598530 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3853 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3854 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51598560 with h5 | h5
          · rcases Nat.lt_or_ge b 51598550 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3855 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3856 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3857 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51598600 with h9 | h9
        · rcases Nat.lt_or_ge b 51598590 with h8 | h8
          · rcases Nat.lt_or_ge b 51598580 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3858 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3859 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3860 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51598620 with h11 | h11
          · rcases Nat.lt_or_ge b 51598610 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3861 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3862 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3863 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51598690 with h18 | h18
      · rcases Nat.lt_or_ge b 51598660 with h15 | h15
        · rcases Nat.lt_or_ge b 51598650 with h14 | h14
          · rcases Nat.lt_or_ge b 51598640 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3864 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3865 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3866 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51598680 with h17 | h17
          · rcases Nat.lt_or_ge b 51598670 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3867 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3868 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3869 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51598720 with h21 | h21
        · rcases Nat.lt_or_ge b 51598710 with h20 | h20
          · rcases Nat.lt_or_ge b 51598700 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3870 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3871 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3872 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51598740 with h23 | h23
          · rcases Nat.lt_or_ge b 51598730 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3873 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3874 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3875 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 51598880 with h37 | h37
    · rcases Nat.lt_or_ge b 51598820 with h31 | h31
      · rcases Nat.lt_or_ge b 51598790 with h28 | h28
        · rcases Nat.lt_or_ge b 51598770 with h26 | h26
          · rcases Nat.lt_or_ge b 51598760 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3876 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3877 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51598780 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3878 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3879 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51598810 with h30 | h30
          · rcases Nat.lt_or_ge b 51598800 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3880 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3881 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3882 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51598850 with h34 | h34
        · rcases Nat.lt_or_ge b 51598840 with h33 | h33
          · rcases Nat.lt_or_ge b 51598830 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3883 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3884 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3885 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51598870 with h36 | h36
          · rcases Nat.lt_or_ge b 51598860 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3886 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3887 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3888 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51598940 with h43 | h43
      · rcases Nat.lt_or_ge b 51598910 with h40 | h40
        · rcases Nat.lt_or_ge b 51598900 with h39 | h39
          · rcases Nat.lt_or_ge b 51598890 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3889 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3890 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3891 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51598930 with h42 | h42
          · rcases Nat.lt_or_ge b 51598920 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3892 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3893 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3894 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51598970 with h46 | h46
        · rcases Nat.lt_or_ge b 51598960 with h45 | h45
          · rcases Nat.lt_or_ge b 51598950 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3895 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3896 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3897 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51598990 with h48 | h48
          · rcases Nat.lt_or_ge b 51598980 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3898 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3899 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3900 b hb (by omega) (by omega)
