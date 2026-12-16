-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_34
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:15:51.975255+00:00
-- url     : https://prove2.me/submissions/3155622f-beb3-474d-bf0b-e76414c92963

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_36.hex_b2.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_34_b52999850
import Theorems.hex_59.hex_e3.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_34_b52999851
import Theorems.hex_53.hex_85.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_34_b52999852
import Theorems.hex_5d.hex_98.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_34_b52999853
import Theorems.hex_62.hex_b2.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_34_b52999854
import Theorems.hex_35.hex_65.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_34_b52999855
import Theorems.hex_66.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_34_b52999856
import Theorems.hex_f6.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_34_b52999857
import Theorems.hex_dd.hex_ab.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_34_b52999858
import Theorems.hex_47.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_34_b52999859
import Theorems.hex_6c.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_34_b52999860
import Theorems.hex_2c.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_34_b52999861
import Theorems.hex_fd.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_34_b52999862
import Theorems.hex_fc.hex_90.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_34_b52999863
import Theorems.hex_19.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_34_b52999864
import Theorems.hex_cf.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_34_b52999865
import Theorems.hex_10.hex_47.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_34_b52999866
import Theorems.hex_e3.hex_03.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_34_b52999867
import Theorems.hex_24.hex_ea.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_34_b52999868
import Theorems.hex_3e.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_34_b52999869
import Theorems.hex_4e.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_34_b52999870
import Theorems.hex_f1.hex_5d.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_34_b52999871
import Theorems.hex_cf.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_34_b52999872
import Theorems.hex_1a.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_34_b52999873
import Theorems.hex_81.hex_9c.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_34_b52999874

set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

open scoped BigOperators Classical

theorem solution
    (b : Nat) (hb : b < 400000001)
    (hlo : 52999850 <= b) (hhi : b < 52999875) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
        n = p + q := by
  by_cases hk0 : b < 52999851
  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_34_b52999850 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52999852
    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_34_b52999851 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52999853
      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_34_b52999852 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52999854
        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_34_b52999853 b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52999855
          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_34_b52999854 b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52999856
            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_34_b52999855 b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52999857
              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_34_b52999856 b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52999858
                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_34_b52999857 b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52999859
                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_34_b52999858 b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52999860
                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_34_b52999859 b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52999861
                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_34_b52999860 b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52999862
                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_34_b52999861 b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52999863
                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_34_b52999862 b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52999864
                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_34_b52999863 b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52999865
                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_34_b52999864 b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52999866
                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_34_b52999865 b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52999867
                                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_34_b52999866 b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52999868
                                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_34_b52999867 b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52999869
                                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_34_b52999868 b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52999870
                                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_34_b52999869 b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52999871
                                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_34_b52999870 b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52999872
                                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_34_b52999871 b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52999873
                                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_34_b52999872 b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52999874
                                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_34_b52999873 b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_warzone_34_b52999874 b hb (by omega) (by omega)
