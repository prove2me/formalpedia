-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_19
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:10:42.99286+00:00
-- url     : https://prove2.me/submissions/6d4f00ca-9eba-4bde-91d6-035a75df1d05

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_94.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999475
import Theorems.hex_94.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999476
import Theorems.hex_5f.hex_98.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999477
import Theorems.hex_a2.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999478
import Theorems.hex_cf.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999479
import Theorems.hex_2b.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999480
import Theorems.hex_74.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999481
import Theorems.hex_0a.hex_9c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999482
import Theorems.hex_8f.hex_a6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999483
import Theorems.hex_e2.hex_34.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999484
import Theorems.hex_ae.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999485
import Theorems.hex_5d.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999486
import Theorems.hex_0e.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999487
import Theorems.hex_6b.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999488
import Theorems.hex_52.hex_3f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999489
import Theorems.hex_bb.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999490
import Theorems.hex_a0.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999491
import Theorems.hex_c4.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999492
import Theorems.hex_f3.hex_38.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999493
import Theorems.hex_fa.hex_67.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999494
import Theorems.hex_4b.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999495
import Theorems.hex_72.hex_c6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999496
import Theorems.hex_18.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999497
import Theorems.hex_81.hex_7c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999498
import Theorems.hex_41.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999499

set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

open scoped BigOperators Classical

theorem solution
    (b : Nat) (hb : b < 400000001)
    (hlo : 52999475 <= b) (hhi : b < 52999500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  by_cases hk0 : b < 52999476
  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999475 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52999477
    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999476 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52999478
      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999477 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52999479
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999478 b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52999480
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999479 b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52999481
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999480 b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52999482
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999481 b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52999483
                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999482 b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52999484
                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999483 b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52999485
                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999484 b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52999486
                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999485 b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52999487
                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999486 b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52999488
                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999487 b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52999489
                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999488 b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52999490
                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999489 b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52999491
                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999490 b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52999492
                                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999491 b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52999493
                                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999492 b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52999494
                                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999493 b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52999495
                                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999494 b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52999496
                                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999495 b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52999497
                                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999496 b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52999498
                                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999497 b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52999499
                                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999498 b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999499 b hb (by omega) (by omega)
