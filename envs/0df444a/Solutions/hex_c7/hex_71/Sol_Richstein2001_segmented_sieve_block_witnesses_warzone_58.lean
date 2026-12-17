-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_58
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:25:37.734657+00:00
-- url     : https://prove2.me/submissions/d2fcc7ea-3ba7-4a25-8398-5a8155d4508c

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_7b.hex_e3.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_58_b52065450
import Theorems.hex_56.hex_88.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_58_b52065451
import Theorems.hex_71.hex_95.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_58_b52065452
import Theorems.hex_1c.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_58_b52065453
import Theorems.hex_6e.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_58_b52065454
import Theorems.hex_8c.hex_b2.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_58_b52065455
import Theorems.hex_cd.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_58_b52065456
import Theorems.hex_d8.hex_03.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_58_b52065457
import Theorems.hex_2d.hex_7b.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_58_b52065458
import Theorems.hex_25.hex_07.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_58_b52065459
import Theorems.hex_29.hex_99.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_58_b52065460
import Theorems.hex_da.hex_88.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_58_b52065461
import Theorems.hex_ea.hex_7c.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_58_b52065462
import Theorems.hex_4b.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_58_b52065463
import Theorems.hex_0b.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_58_b52065464
import Theorems.hex_82.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_58_b52065465
import Theorems.hex_b2.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_58_b52065466
import Theorems.hex_67.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_58_b52065467
import Theorems.hex_5e.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_58_b52065468
import Theorems.hex_8b.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_58_b52065469
import Theorems.hex_ba.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_58_b52065470
import Theorems.hex_90.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_58_b52065471
import Theorems.hex_ac.hex_ec.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_58_b52065472
import Theorems.hex_fa.hex_47.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_58_b52065473
import Theorems.hex_c3.hex_c5.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_58_b52065474

set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

open scoped BigOperators Classical

theorem solution
    (b : Nat) (hb : b < 400000001)
    (hlo : 52065450 <= b) (hhi : b < 52065475) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
        n = p + q := by
  by_cases hk0 : b < 52065451
  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_58_b52065450 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52065452
    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_58_b52065451 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52065453
      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_58_b52065452 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52065454
        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_58_b52065453 b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52065455
          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_58_b52065454 b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52065456
            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_58_b52065455 b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52065457
              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_58_b52065456 b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52065458
                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_58_b52065457 b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52065459
                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_58_b52065458 b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52065460
                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_58_b52065459 b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52065461
                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_58_b52065460 b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52065462
                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_58_b52065461 b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52065463
                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_58_b52065462 b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52065464
                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_58_b52065463 b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52065465
                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_58_b52065464 b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52065466
                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_58_b52065465 b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52065467
                                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_58_b52065466 b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52065468
                                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_58_b52065467 b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52065469
                                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_58_b52065468 b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52065470
                                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_58_b52065469 b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52065471
                                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_58_b52065470 b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52065472
                                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_58_b52065471 b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52065473
                                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_58_b52065472 b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52065474
                                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_58_b52065473 b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_warzone_58_b52065474 b hb (by omega) (by omega)
