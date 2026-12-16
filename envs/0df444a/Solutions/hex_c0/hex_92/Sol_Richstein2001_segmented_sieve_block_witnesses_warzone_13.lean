-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_13
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:27:52.898484+00:00
-- url     : https://prove2.me/submissions/3f7ed7f6-05e8-4781-9338-a47c973a4b35

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_44.hex_e9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999325
import Theorems.hex_82.hex_08.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999326
import Theorems.hex_e0.hex_58.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999327
import Theorems.hex_d7.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999328
import Theorems.hex_ee.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999329
import Theorems.hex_5d.hex_4d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999330
import Theorems.hex_cb.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999331
import Theorems.hex_e8.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999332
import Theorems.hex_29.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999333
import Theorems.hex_cb.hex_46.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999334
import Theorems.hex_c6.hex_f7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999335
import Theorems.hex_6d.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999336
import Theorems.hex_68.hex_52.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999337
import Theorems.hex_c2.hex_17.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999338
import Theorems.hex_26.hex_0e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999339
import Theorems.hex_f3.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999340
import Theorems.hex_6a.hex_00.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999341
import Theorems.hex_99.hex_3e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999342
import Theorems.hex_c8.hex_03.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999343
import Theorems.hex_49.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999344
import Theorems.hex_b4.hex_88.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999345
import Theorems.hex_ce.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999346
import Theorems.hex_bd.hex_22.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999347
import Theorems.hex_16.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999348
import Theorems.hex_d9.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999349

set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

open scoped BigOperators Classical

theorem solution
    (b : Nat) (hb : b < 400000001)
    (hlo : 52999325 <= b) (hhi : b < 52999350) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  by_cases hk0 : b < 52999326
  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999325 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52999327
    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999326 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52999328
      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999327 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52999329
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999328 b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52999330
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999329 b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52999331
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999330 b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52999332
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999331 b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52999333
                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999332 b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52999334
                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999333 b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52999335
                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999334 b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52999336
                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999335 b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52999337
                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999336 b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52999338
                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999337 b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52999339
                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999338 b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52999340
                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999339 b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52999341
                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999340 b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52999342
                                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999341 b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52999343
                                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999342 b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52999344
                                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999343 b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52999345
                                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999344 b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52999346
                                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999345 b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52999347
                                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999346 b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52999348
                                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999347 b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52999349
                                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999348 b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999349 b hb (by omega) (by omega)
