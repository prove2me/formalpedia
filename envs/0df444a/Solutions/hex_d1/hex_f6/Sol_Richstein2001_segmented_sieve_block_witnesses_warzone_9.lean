-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_9
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:25:39.562796+00:00
-- url     : https://prove2.me/submissions/13644abd-c98f-4317-8309-8f1e707e8a5a

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_48.hex_58.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999225
import Theorems.hex_0c.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999226
import Theorems.hex_dd.hex_b0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999227
import Theorems.hex_68.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999228
import Theorems.hex_02.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999229
import Theorems.hex_e1.hex_7e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999230
import Theorems.hex_56.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999231
import Theorems.hex_68.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999232
import Theorems.hex_12.hex_5b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999233
import Theorems.hex_95.hex_52.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999234
import Theorems.hex_67.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999235
import Theorems.hex_4e.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999236
import Theorems.hex_95.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999237
import Theorems.hex_b4.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999238
import Theorems.hex_6d.hex_ec.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999239
import Theorems.hex_8e.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999240
import Theorems.hex_61.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999241
import Theorems.hex_47.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999242
import Theorems.hex_ba.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999243
import Theorems.hex_45.hex_9f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999244
import Theorems.hex_56.hex_3f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999245
import Theorems.hex_04.hex_c9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999246
import Theorems.hex_2a.hex_0b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999247
import Theorems.hex_b5.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999248
import Theorems.hex_38.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999249

set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

open scoped BigOperators Classical

theorem solution
    (b : Nat) (hb : b < 400000001)
    (hlo : 52999225 <= b) (hhi : b < 52999250) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  by_cases hk0 : b < 52999226
  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999225 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52999227
    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999226 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52999228
      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999227 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52999229
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999228 b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52999230
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999229 b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52999231
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999230 b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52999232
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999231 b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52999233
                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999232 b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52999234
                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999233 b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52999235
                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999234 b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52999236
                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999235 b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52999237
                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999236 b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52999238
                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999237 b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52999239
                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999238 b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52999240
                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999239 b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52999241
                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999240 b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52999242
                                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999241 b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52999243
                                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999242 b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52999244
                                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999243 b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52999245
                                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999244 b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52999246
                                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999245 b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52999247
                                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999246 b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52999248
                                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999247 b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52999249
                                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999248 b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999249 b hb (by omega) (by omega)
