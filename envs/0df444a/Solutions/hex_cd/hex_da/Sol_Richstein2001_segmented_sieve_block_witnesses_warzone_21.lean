-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_21
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:41:23.670845+00:00
-- url     : https://prove2.me/submissions/3a26152c-9dd1-4241-8693-68b8d0c82d87

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_d2.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_21_b52999525
import Theorems.hex_40.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_21_b52999526
import Theorems.hex_a2.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_21_b52999527
import Theorems.hex_66.hex_23.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_21_b52999528
import Theorems.hex_d0.hex_34.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_21_b52999529
import Theorems.hex_ba.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_21_b52999530
import Theorems.hex_96.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_21_b52999531
import Theorems.hex_ac.hex_22.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_21_b52999532
import Theorems.hex_21.hex_03.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_21_b52999533
import Theorems.hex_01.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_21_b52999534
import Theorems.hex_00.hex_22.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_21_b52999535
import Theorems.hex_59.hex_9c.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_21_b52999536
import Theorems.hex_7a.hex_d6.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_21_b52999537
import Theorems.hex_ba.hex_88.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_21_b52999538
import Theorems.hex_f5.hex_ad.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_21_b52999539
import Theorems.hex_94.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_21_b52999540
import Theorems.hex_75.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_21_b52999541
import Theorems.hex_b1.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_21_b52999542
import Theorems.hex_5e.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_21_b52999543
import Theorems.hex_c2.hex_47.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_21_b52999544
import Theorems.hex_67.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_21_b52999545
import Theorems.hex_ba.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_21_b52999546
import Theorems.hex_7b.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_21_b52999547
import Theorems.hex_ff.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_21_b52999548
import Theorems.hex_c3.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_21_b52999549

set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

open scoped BigOperators Classical

theorem solution
    (b : Nat) (hb : b < 400000001)
    (hlo : 52999525 <= b) (hhi : b < 52999550) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
        n = p + q := by
  by_cases hk0 : b < 52999526
  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_21_b52999525 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52999527
    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_21_b52999526 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52999528
      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_21_b52999527 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52999529
        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_21_b52999528 b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52999530
          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_21_b52999529 b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52999531
            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_21_b52999530 b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52999532
              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_21_b52999531 b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52999533
                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_21_b52999532 b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52999534
                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_21_b52999533 b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52999535
                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_21_b52999534 b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52999536
                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_21_b52999535 b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52999537
                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_21_b52999536 b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52999538
                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_21_b52999537 b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52999539
                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_21_b52999538 b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52999540
                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_21_b52999539 b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52999541
                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_21_b52999540 b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52999542
                                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_21_b52999541 b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52999543
                                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_21_b52999542 b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52999544
                                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_21_b52999543 b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52999545
                                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_21_b52999544 b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52999546
                                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_21_b52999545 b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52999547
                                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_21_b52999546 b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52999548
                                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_21_b52999547 b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52999549
                                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_21_b52999548 b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_warzone_21_b52999549 b hb (by omega) (by omega)
