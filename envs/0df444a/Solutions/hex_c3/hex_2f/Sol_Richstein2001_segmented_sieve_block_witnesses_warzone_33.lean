-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_33
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:15:47.825065+00:00
-- url     : https://prove2.me/submissions/04e6a75f-6bfb-4f1a-9279-26e55b35708d

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_af.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_33_b52999825
import Theorems.hex_19.hex_e9.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_33_b52999826
import Theorems.hex_06.hex_bd.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_33_b52999827
import Theorems.hex_8f.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_33_b52999828
import Theorems.hex_59.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_33_b52999829
import Theorems.hex_a0.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_33_b52999830
import Theorems.hex_ab.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_33_b52999831
import Theorems.hex_45.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_33_b52999832
import Theorems.hex_ab.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_33_b52999833
import Theorems.hex_79.hex_7c.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_33_b52999834
import Theorems.hex_8f.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_33_b52999835
import Theorems.hex_ab.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_33_b52999836
import Theorems.hex_9f.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_33_b52999837
import Theorems.hex_10.hex_58.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_33_b52999838
import Theorems.hex_c5.hex_08.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_33_b52999839
import Theorems.hex_3f.hex_0b.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_33_b52999840
import Theorems.hex_7b.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_33_b52999841
import Theorems.hex_46.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_33_b52999842
import Theorems.hex_93.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_33_b52999843
import Theorems.hex_44.hex_47.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_33_b52999844
import Theorems.hex_40.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_33_b52999845
import Theorems.hex_e6.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_33_b52999846
import Theorems.hex_9e.hex_df.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_33_b52999847
import Theorems.hex_d0.hex_3f.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_33_b52999848
import Theorems.hex_33.hex_11.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_33_b52999849

set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

open scoped BigOperators Classical

theorem solution
    (b : Nat) (hb : b < 400000001)
    (hlo : 52999825 <= b) (hhi : b < 52999850) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
        n = p + q := by
  by_cases hk0 : b < 52999826
  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_33_b52999825 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52999827
    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_33_b52999826 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52999828
      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_33_b52999827 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52999829
        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_33_b52999828 b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52999830
          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_33_b52999829 b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52999831
            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_33_b52999830 b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52999832
              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_33_b52999831 b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52999833
                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_33_b52999832 b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52999834
                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_33_b52999833 b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52999835
                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_33_b52999834 b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52999836
                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_33_b52999835 b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52999837
                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_33_b52999836 b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52999838
                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_33_b52999837 b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52999839
                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_33_b52999838 b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52999840
                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_33_b52999839 b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52999841
                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_33_b52999840 b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52999842
                                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_33_b52999841 b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52999843
                                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_33_b52999842 b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52999844
                                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_33_b52999843 b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52999845
                                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_33_b52999844 b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52999846
                                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_33_b52999845 b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52999847
                                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_33_b52999846 b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52999848
                                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_33_b52999847 b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52999849
                                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_33_b52999848 b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_warzone_33_b52999849 b hb (by omega) (by omega)
