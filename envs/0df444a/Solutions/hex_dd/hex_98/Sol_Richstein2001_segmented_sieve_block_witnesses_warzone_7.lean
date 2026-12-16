-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_7
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T16:50:07.97657+00:00
-- url     : https://prove2.me/submissions/dd584a69-06f0-4174-89ef-3ee189eb5166

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_e2.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999175
import Theorems.hex_3f.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999176
import Theorems.hex_68.hex_0a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999177
import Theorems.hex_34.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999178
import Theorems.hex_01.hex_78.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999179
import Theorems.hex_87.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999180
import Theorems.hex_30.hex_29.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999181
import Theorems.hex_fc.hex_80.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999182
import Theorems.hex_e2.hex_3b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999183
import Theorems.hex_2b.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999184
import Theorems.hex_4c.hex_6a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999185
import Theorems.hex_6c.hex_07.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999186
import Theorems.hex_db.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999187
import Theorems.hex_b3.hex_ef.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999188
import Theorems.hex_80.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999189
import Theorems.hex_e6.hex_e7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999190
import Theorems.hex_87.hex_34.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999191
import Theorems.hex_db.hex_ff.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999192
import Theorems.hex_8d.hex_33.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999193
import Theorems.hex_cb.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999194
import Theorems.hex_6f.hex_27.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999195
import Theorems.hex_59.hex_4c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999196
import Theorems.hex_53.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999197
import Theorems.hex_2e.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999198
import Theorems.hex_3b.hex_6b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999199

set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

open scoped BigOperators Classical

theorem solution
    (b : Nat) (hb : b < 400000001)
    (hlo : 52999175 <= b) (hhi : b < 52999200) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  by_cases hk0 : b < 52999176
  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999175 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52999177
    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999176 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52999178
      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999177 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52999179
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999178 b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52999180
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999179 b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52999181
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999180 b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52999182
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999181 b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52999183
                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999182 b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52999184
                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999183 b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52999185
                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999184 b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52999186
                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999185 b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52999187
                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999186 b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52999188
                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999187 b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52999189
                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999188 b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52999190
                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999189 b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52999191
                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999190 b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52999192
                                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999191 b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52999193
                                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999192 b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52999194
                                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999193 b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52999195
                                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999194 b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52999196
                                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999195 b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52999197
                                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999196 b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52999198
                                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999197 b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52999199
                                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999198 b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999199 b hb (by omega) (by omega)
