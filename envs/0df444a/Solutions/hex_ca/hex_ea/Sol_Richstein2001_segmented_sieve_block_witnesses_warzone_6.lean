-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_6
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T16:50:07.340823+00:00
-- url     : https://prove2.me/submissions/a714ec7c-96c9-4370-a45d-f7f6f4152d85

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_e5.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999150
import Theorems.hex_6a.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999151
import Theorems.hex_a8.hex_fc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999152
import Theorems.hex_4e.hex_ef.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999153
import Theorems.hex_5f.hex_90.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999154
import Theorems.hex_0d.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999155
import Theorems.hex_25.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999156
import Theorems.hex_3a.hex_04.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999157
import Theorems.hex_e3.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999158
import Theorems.hex_30.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999159
import Theorems.hex_7d.hex_90.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999160
import Theorems.hex_3a.hex_85.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999161
import Theorems.hex_6c.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999162
import Theorems.hex_63.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999163
import Theorems.hex_cd.hex_58.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999164
import Theorems.hex_3d.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999165
import Theorems.hex_dd.hex_5e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999166
import Theorems.hex_31.hex_da.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999167
import Theorems.hex_bd.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999168
import Theorems.hex_ad.hex_b0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999169
import Theorems.hex_f7.hex_85.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999170
import Theorems.hex_f9.hex_27.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999171
import Theorems.hex_c4.hex_62.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999172
import Theorems.hex_0d.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999173
import Theorems.hex_7c.hex_90.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999174

set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

open scoped BigOperators Classical

theorem solution
    (b : Nat) (hb : b < 400000001)
    (hlo : 52999150 <= b) (hhi : b < 52999175) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  by_cases hk0 : b < 52999151
  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999150 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52999152
    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999151 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52999153
      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999152 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52999154
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999153 b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52999155
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999154 b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52999156
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999155 b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52999157
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999156 b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52999158
                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999157 b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52999159
                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999158 b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52999160
                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999159 b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52999161
                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999160 b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52999162
                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999161 b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52999163
                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999162 b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52999164
                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999163 b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52999165
                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999164 b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52999166
                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999165 b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52999167
                                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999166 b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52999168
                                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999167 b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52999169
                                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999168 b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52999170
                                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999169 b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52999171
                                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999170 b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52999172
                                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999171 b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52999173
                                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999172 b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52999174
                                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999173 b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999174 b hb (by omega) (by omega)
