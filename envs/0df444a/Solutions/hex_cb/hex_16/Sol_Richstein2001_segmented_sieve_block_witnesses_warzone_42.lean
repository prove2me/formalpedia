-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_42
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:28:52.386163+00:00
-- url     : https://prove2.me/submissions/3d9fd37d-4861-427a-a824-109071beb609

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_a5.hex_99.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_42_b52065050
import Theorems.hex_d7.hex_21.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_42_b52065051
import Theorems.hex_cb.hex_30.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_42_b52065052
import Theorems.hex_4a.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_42_b52065053
import Theorems.hex_2f.hex_3f.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_42_b52065054
import Theorems.hex_3d.hex_91.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_42_b52065055
import Theorems.hex_b0.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_42_b52065056
import Theorems.hex_6d.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_42_b52065057
import Theorems.hex_60.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_42_b52065058
import Theorems.hex_f0.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_42_b52065059
import Theorems.hex_67.hex_fb.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_42_b52065060
import Theorems.hex_2c.hex_ca.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_42_b52065061
import Theorems.hex_b3.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_42_b52065062
import Theorems.hex_df.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_42_b52065063
import Theorems.hex_ce.hex_46.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_42_b52065064
import Theorems.hex_f0.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_42_b52065065
import Theorems.hex_fc.hex_85.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_42_b52065066
import Theorems.hex_e8.hex_ea.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_42_b52065067
import Theorems.hex_9a.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_42_b52065068
import Theorems.hex_b5.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_42_b52065069
import Theorems.hex_96.hex_ee.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_42_b52065070
import Theorems.hex_5e.hex_e3.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_42_b52065071
import Theorems.hex_39.hex_92.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_42_b52065072
import Theorems.hex_43.hex_78.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_42_b52065073
import Theorems.hex_f9.hex_39.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_42_b52065074

set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

open scoped BigOperators Classical

theorem solution
    (b : Nat) (hb : b < 400000001)
    (hlo : 52065050 <= b) (hhi : b < 52065075) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
        n = p + q := by
  by_cases hk0 : b < 52065051
  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_42_b52065050 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52065052
    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_42_b52065051 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52065053
      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_42_b52065052 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52065054
        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_42_b52065053 b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52065055
          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_42_b52065054 b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52065056
            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_42_b52065055 b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52065057
              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_42_b52065056 b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52065058
                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_42_b52065057 b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52065059
                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_42_b52065058 b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52065060
                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_42_b52065059 b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52065061
                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_42_b52065060 b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52065062
                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_42_b52065061 b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52065063
                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_42_b52065062 b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52065064
                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_42_b52065063 b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52065065
                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_42_b52065064 b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52065066
                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_42_b52065065 b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52065067
                                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_42_b52065066 b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52065068
                                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_42_b52065067 b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52065069
                                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_42_b52065068 b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52065070
                                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_42_b52065069 b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52065071
                                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_42_b52065070 b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52065072
                                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_42_b52065071 b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52065073
                                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_42_b52065072 b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52065074
                                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_42_b52065073 b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_warzone_42_b52065074 b hb (by omega) (by omega)
