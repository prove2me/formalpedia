-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_s78
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-14T15:43:43.764547+00:00
-- url     : https://prove2.me/submissions/747938bd-f86c-409a-bdf6-0e121ddc5ff8

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_35.hex_69.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3851
import Theorems.hex_cb.hex_17.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3852
import Theorems.hex_bf.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3853
import Theorems.hex_94.hex_39.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3854
import Theorems.hex_a3.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3855
import Theorems.hex_b7.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3856
import Theorems.hex_eb.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3857
import Theorems.hex_38.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3858
import Theorems.hex_95.hex_ae.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3859
import Theorems.hex_db.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3860
import Theorems.hex_ec.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3861
import Theorems.hex_f7.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3862
import Theorems.hex_0e.hex_65.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3863
import Theorems.hex_a2.hex_fc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3864
import Theorems.hex_51.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3865
import Theorems.hex_26.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3866
import Theorems.hex_f3.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3867
import Theorems.hex_8b.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3868
import Theorems.hex_41.hex_0a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3869
import Theorems.hex_02.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3870
import Theorems.hex_17.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3871
import Theorems.hex_f3.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3872
import Theorems.hex_9b.hex_3d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3873
import Theorems.hex_d2.hex_e3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3874
import Theorems.hex_f2.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3875
import Theorems.hex_e5.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3876
import Theorems.hex_d2.hex_14.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3877
import Theorems.hex_6c.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3878
import Theorems.hex_fc.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3879
import Theorems.hex_c6.hex_80.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3880
import Theorems.hex_e3.hex_a6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3881
import Theorems.hex_88.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3882
import Theorems.hex_0a.hex_76.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3883
import Theorems.hex_3c.hex_c3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3884
import Theorems.hex_ab.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3885
import Theorems.hex_d2.hex_5a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3886
import Theorems.hex_87.hex_69.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3887
import Theorems.hex_74.hex_0a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3888
import Theorems.hex_2c.hex_a3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3889
import Theorems.hex_fc.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3890
import Theorems.hex_0f.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3891
import Theorems.hex_2d.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3892
import Theorems.hex_9c.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3893
import Theorems.hex_07.hex_14.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3894
import Theorems.hex_3a.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3895
import Theorems.hex_46.hex_1b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3896
import Theorems.hex_01.hex_7c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3897
import Theorems.hex_4c.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3898
import Theorems.hex_9f.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3899
import Theorems.hex_ec.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3900

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_s78` (blocks [51838500, 51839000)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51838500 <= b) (hhi : b < 51839000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 51838750 with h24 | h24
  · rcases Nat.lt_or_ge b 51838630 with h12 | h12
    · rcases Nat.lt_or_ge b 51838570 with h6 | h6
      · rcases Nat.lt_or_ge b 51838540 with h3 | h3
        · rcases Nat.lt_or_ge b 51838520 with h1 | h1
          · rcases Nat.lt_or_ge b 51838510 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3851 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3852 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51838530 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3853 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3854 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51838560 with h5 | h5
          · rcases Nat.lt_or_ge b 51838550 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3855 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3856 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3857 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51838600 with h9 | h9
        · rcases Nat.lt_or_ge b 51838590 with h8 | h8
          · rcases Nat.lt_or_ge b 51838580 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3858 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3859 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3860 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51838620 with h11 | h11
          · rcases Nat.lt_or_ge b 51838610 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3861 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3862 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3863 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51838690 with h18 | h18
      · rcases Nat.lt_or_ge b 51838660 with h15 | h15
        · rcases Nat.lt_or_ge b 51838650 with h14 | h14
          · rcases Nat.lt_or_ge b 51838640 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3864 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3865 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3866 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51838680 with h17 | h17
          · rcases Nat.lt_or_ge b 51838670 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3867 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3868 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3869 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51838720 with h21 | h21
        · rcases Nat.lt_or_ge b 51838710 with h20 | h20
          · rcases Nat.lt_or_ge b 51838700 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3870 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3871 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3872 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51838740 with h23 | h23
          · rcases Nat.lt_or_ge b 51838730 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3873 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3874 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3875 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 51838880 with h37 | h37
    · rcases Nat.lt_or_ge b 51838820 with h31 | h31
      · rcases Nat.lt_or_ge b 51838790 with h28 | h28
        · rcases Nat.lt_or_ge b 51838770 with h26 | h26
          · rcases Nat.lt_or_ge b 51838760 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3876 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3877 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51838780 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3878 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3879 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51838810 with h30 | h30
          · rcases Nat.lt_or_ge b 51838800 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3880 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3881 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3882 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51838850 with h34 | h34
        · rcases Nat.lt_or_ge b 51838840 with h33 | h33
          · rcases Nat.lt_or_ge b 51838830 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3883 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3884 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3885 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51838870 with h36 | h36
          · rcases Nat.lt_or_ge b 51838860 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3886 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3887 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3888 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51838940 with h43 | h43
      · rcases Nat.lt_or_ge b 51838910 with h40 | h40
        · rcases Nat.lt_or_ge b 51838900 with h39 | h39
          · rcases Nat.lt_or_ge b 51838890 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3889 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3890 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3891 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51838930 with h42 | h42
          · rcases Nat.lt_or_ge b 51838920 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3892 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3893 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3894 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51838970 with h46 | h46
        · rcases Nat.lt_or_ge b 51838960 with h45 | h45
          · rcases Nat.lt_or_ge b 51838950 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3895 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3896 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3897 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51838990 with h48 | h48
          · rcases Nat.lt_or_ge b 51838980 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3898 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3899 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3900 b hb (by omega) (by omega)
