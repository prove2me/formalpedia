-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_3
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T16:49:21.344335+00:00
-- url     : https://prove2.me/submissions/16947f53-1f28-4583-9b59-3cfd25d8aea6

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_81.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999075
import Theorems.hex_1d.hex_94.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999076
import Theorems.hex_77.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999077
import Theorems.hex_80.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999078
import Theorems.hex_9d.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999079
import Theorems.hex_c4.hex_04.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999080
import Theorems.hex_29.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999081
import Theorems.hex_ae.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999082
import Theorems.hex_25.hex_a4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999083
import Theorems.hex_10.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999084
import Theorems.hex_90.hex_98.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999085
import Theorems.hex_4e.hex_f4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999086
import Theorems.hex_dd.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999087
import Theorems.hex_13.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999088
import Theorems.hex_1f.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999089
import Theorems.hex_c6.hex_e3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999090
import Theorems.hex_87.hex_07.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999091
import Theorems.hex_d9.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999092
import Theorems.hex_93.hex_57.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999093
import Theorems.hex_24.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999094
import Theorems.hex_57.hex_a4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999095
import Theorems.hex_7d.hex_bf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999096
import Theorems.hex_7d.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999097
import Theorems.hex_60.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999098
import Theorems.hex_66.hex_7e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999099

set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

open scoped BigOperators Classical

theorem solution
    (b : Nat) (hb : b < 400000001)
    (hlo : 52999075 <= b) (hhi : b < 52999100) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  by_cases hk0 : b < 52999076
  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999075 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52999077
    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999076 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52999078
      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999077 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52999079
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999078 b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52999080
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999079 b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52999081
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999080 b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52999082
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999081 b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52999083
                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999082 b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52999084
                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999083 b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52999085
                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999084 b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52999086
                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999085 b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52999087
                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999086 b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52999088
                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999087 b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52999089
                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999088 b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52999090
                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999089 b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52999091
                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999090 b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52999092
                                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999091 b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52999093
                                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999092 b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52999094
                                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999093 b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52999095
                                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999094 b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52999096
                                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999095 b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52999097
                                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999096 b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52999098
                                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999097 b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52999099
                                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999098 b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999099 b hb (by omega) (by omega)
