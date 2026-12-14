-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_s17
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T16:11:32.175618+00:00
-- url     : https://prove2.me/submissions/0577271e-4809-4739-8909-bf3ccc3c8a39

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_32.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0801
import Theorems.hex_3e.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0802
import Theorems.hex_b8.hex_88.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0803
import Theorems.hex_1e.hex_39.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0804
import Theorems.hex_42.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0805
import Theorems.hex_b4.hex_5f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0806
import Theorems.hex_79.hex_eb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0807
import Theorems.hex_5f.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0808
import Theorems.hex_59.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0809
import Theorems.hex_46.hex_02.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0810
import Theorems.hex_bb.hex_9f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0811
import Theorems.hex_1f.hex_04.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0812
import Theorems.hex_59.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0813
import Theorems.hex_c9.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0814
import Theorems.hex_87.hex_7e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0815
import Theorems.hex_fb.hex_98.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0816
import Theorems.hex_25.hex_9f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0817
import Theorems.hex_06.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0818
import Theorems.hex_67.hex_d6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0819
import Theorems.hex_d2.hex_0e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0820
import Theorems.hex_38.hex_e6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0821
import Theorems.hex_b6.hex_e2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0822
import Theorems.hex_f9.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0823
import Theorems.hex_f5.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0824
import Theorems.hex_67.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0825
import Theorems.hex_7c.hex_69.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0826
import Theorems.hex_54.hex_69.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0827
import Theorems.hex_e1.hex_1b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0828
import Theorems.hex_be.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0829
import Theorems.hex_6d.hex_3e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0830
import Theorems.hex_2b.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0831
import Theorems.hex_c1.hex_3b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0832
import Theorems.hex_35.hex_54.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0833
import Theorems.hex_41.hex_7b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0834
import Theorems.hex_68.hex_33.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0835
import Theorems.hex_26.hex_41.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0836
import Theorems.hex_d1.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0837
import Theorems.hex_a7.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0838
import Theorems.hex_be.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0839
import Theorems.hex_b7.hex_4d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0840
import Theorems.hex_3b.hex_52.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0841
import Theorems.hex_1d.hex_2c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0842
import Theorems.hex_51.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0843
import Theorems.hex_bb.hex_78.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0844
import Theorems.hex_70.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0845
import Theorems.hex_0f.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0846
import Theorems.hex_31.hex_a4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0847
import Theorems.hex_c2.hex_6b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0848
import Theorems.hex_31.hex_42.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0849
import Theorems.hex_16.hex_70.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0850

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51288000 <= b) (hhi : b < 51288500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51288250 : b < 51288250 then
    if h_51288120 : b < 51288120 then
      if h_51288060 : b < 51288060 then
        if h_51288030 : b < 51288030 then
          if h_51288010 : b < 51288010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0801 b hb (by omega) (by omega)
          else
            if h_51288020 : b < 51288020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0802 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0803 b hb (by omega) (by omega)
        else
          if h_51288040 : b < 51288040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0804 b hb (by omega) (by omega)
          else
            if h_51288050 : b < 51288050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0805 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0806 b hb (by omega) (by omega)
      else
        if h_51288090 : b < 51288090 then
          if h_51288070 : b < 51288070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0807 b hb (by omega) (by omega)
          else
            if h_51288080 : b < 51288080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0808 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0809 b hb (by omega) (by omega)
        else
          if h_51288100 : b < 51288100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0810 b hb (by omega) (by omega)
          else
            if h_51288110 : b < 51288110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0811 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0812 b hb (by omega) (by omega)
    else
      if h_51288180 : b < 51288180 then
        if h_51288150 : b < 51288150 then
          if h_51288130 : b < 51288130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0813 b hb (by omega) (by omega)
          else
            if h_51288140 : b < 51288140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0814 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0815 b hb (by omega) (by omega)
        else
          if h_51288160 : b < 51288160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0816 b hb (by omega) (by omega)
          else
            if h_51288170 : b < 51288170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0817 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0818 b hb (by omega) (by omega)
      else
        if h_51288210 : b < 51288210 then
          if h_51288190 : b < 51288190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0819 b hb (by omega) (by omega)
          else
            if h_51288200 : b < 51288200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0820 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0821 b hb (by omega) (by omega)
        else
          if h_51288230 : b < 51288230 then
            if h_51288220 : b < 51288220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0822 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0823 b hb (by omega) (by omega)
          else
            if h_51288240 : b < 51288240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0824 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0825 b hb (by omega) (by omega)
  else
    if h_51288370 : b < 51288370 then
      if h_51288310 : b < 51288310 then
        if h_51288280 : b < 51288280 then
          if h_51288260 : b < 51288260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0826 b hb (by omega) (by omega)
          else
            if h_51288270 : b < 51288270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0827 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0828 b hb (by omega) (by omega)
        else
          if h_51288290 : b < 51288290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0829 b hb (by omega) (by omega)
          else
            if h_51288300 : b < 51288300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0830 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0831 b hb (by omega) (by omega)
      else
        if h_51288340 : b < 51288340 then
          if h_51288320 : b < 51288320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0832 b hb (by omega) (by omega)
          else
            if h_51288330 : b < 51288330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0833 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0834 b hb (by omega) (by omega)
        else
          if h_51288350 : b < 51288350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0835 b hb (by omega) (by omega)
          else
            if h_51288360 : b < 51288360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0836 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0837 b hb (by omega) (by omega)
    else
      if h_51288430 : b < 51288430 then
        if h_51288400 : b < 51288400 then
          if h_51288380 : b < 51288380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0838 b hb (by omega) (by omega)
          else
            if h_51288390 : b < 51288390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0839 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0840 b hb (by omega) (by omega)
        else
          if h_51288410 : b < 51288410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0841 b hb (by omega) (by omega)
          else
            if h_51288420 : b < 51288420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0842 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0843 b hb (by omega) (by omega)
      else
        if h_51288460 : b < 51288460 then
          if h_51288440 : b < 51288440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0844 b hb (by omega) (by omega)
          else
            if h_51288450 : b < 51288450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0845 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0846 b hb (by omega) (by omega)
        else
          if h_51288480 : b < 51288480 then
            if h_51288470 : b < 51288470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0847 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0848 b hb (by omega) (by omega)
          else
            if h_51288490 : b < 51288490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0849 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0850 b hb (by omega) (by omega)
