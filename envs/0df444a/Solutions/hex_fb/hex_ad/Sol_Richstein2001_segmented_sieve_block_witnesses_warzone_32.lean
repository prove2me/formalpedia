-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_32
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:08:23.427425+00:00
-- url     : https://prove2.me/submissions/ad9d8e89-0ca4-4ade-af5e-c9627c628acc

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_08.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_32_b52999800
import Theorems.hex_b3.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_32_b52999801
import Theorems.hex_a2.hex_e9.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_32_b52999802
import Theorems.hex_3f.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_32_b52999803
import Theorems.hex_cf.hex_48.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_32_b52999804
import Theorems.hex_e6.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_32_b52999805
import Theorems.hex_e9.hex_a7.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_32_b52999806
import Theorems.hex_2d.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_32_b52999807
import Theorems.hex_f8.hex_b1.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_32_b52999808
import Theorems.hex_28.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_32_b52999809
import Theorems.hex_28.hex_fa.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_32_b52999810
import Theorems.hex_8b.hex_60.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_32_b52999811
import Theorems.hex_28.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_32_b52999812
import Theorems.hex_58.hex_4c.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_32_b52999813
import Theorems.hex_ea.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_32_b52999814
import Theorems.hex_b1.hex_3d.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_32_b52999815
import Theorems.hex_90.hex_e5.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_32_b52999816
import Theorems.hex_9f.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_32_b52999817
import Theorems.hex_ca.hex_69.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_32_b52999818
import Theorems.hex_aa.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_32_b52999819
import Theorems.hex_eb.hex_67.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_32_b52999820
import Theorems.hex_fa.hex_eb.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_32_b52999821
import Theorems.hex_b3.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_32_b52999822
import Theorems.hex_0f.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_32_b52999823
import Theorems.hex_f9.hex_d6.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_32_b52999824

set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

open scoped BigOperators Classical

theorem solution
    (b : Nat) (hb : b < 400000001)
    (hlo : 52999800 <= b) (hhi : b < 52999825) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
        n = p + q := by
  by_cases hk0 : b < 52999801
  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_32_b52999800 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52999802
    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_32_b52999801 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52999803
      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_32_b52999802 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52999804
        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_32_b52999803 b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52999805
          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_32_b52999804 b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52999806
            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_32_b52999805 b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52999807
              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_32_b52999806 b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52999808
                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_32_b52999807 b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52999809
                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_32_b52999808 b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52999810
                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_32_b52999809 b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52999811
                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_32_b52999810 b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52999812
                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_32_b52999811 b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52999813
                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_32_b52999812 b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52999814
                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_32_b52999813 b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52999815
                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_32_b52999814 b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52999816
                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_32_b52999815 b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52999817
                                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_32_b52999816 b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52999818
                                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_32_b52999817 b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52999819
                                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_32_b52999818 b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52999820
                                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_32_b52999819 b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52999821
                                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_32_b52999820 b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52999822
                                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_32_b52999821 b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52999823
                                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_32_b52999822 b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52999824
                                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_32_b52999823 b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_warzone_32_b52999824 b hb (by omega) (by omega)
