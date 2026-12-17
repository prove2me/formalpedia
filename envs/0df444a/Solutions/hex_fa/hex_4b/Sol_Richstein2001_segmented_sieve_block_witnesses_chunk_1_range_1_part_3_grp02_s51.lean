-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_s51
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-17T00:28:31.000565+00:00
-- url     : https://prove2.me/submissions/597d6a9d-2076-4f3d-ab8c-56bd75a69587

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_a0.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_40
import Theorems.hex_7b.hex_90.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_41
import Theorems.hex_cb.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_42
import Theorems.hex_9c.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_43
import Theorems.hex_f1.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_44
import Theorems.hex_bb.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_45
import Theorems.hex_61.hex_46.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_46
import Theorems.hex_66.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_47
import Theorems.hex_43.hex_39.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_48
import Theorems.hex_55.hex_00.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_49
import Theorems.hex_21.hex_f1.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_50
import Theorems.hex_a0.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_51
import Theorems.hex_6e.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_52
import Theorems.hex_35.hex_66.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_53
import Theorems.hex_65.hex_f9.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_54
import Theorems.hex_0a.hex_9d.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_55
import Theorems.hex_61.hex_e2.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_56
import Theorems.hex_79.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_57
import Theorems.hex_c7.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_58
import Theorems.hex_40.hex_65.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_59

set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

open scoped BigOperators Classical

theorem solution
    (b : Nat) (hb : b < 400000001)
    (hlo : 52065000 <= b) (hhi : b < 52065500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
        n = p + q := by
  by_cases hk0 : b < 52065025
  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_40 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52065050
    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_41 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52065075
      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_42 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52065100
        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_43 b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52065125
          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_44 b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52065150
            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_45 b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52065175
              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_46 b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52065200
                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_47 b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52065225
                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_48 b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52065250
                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_49 b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52065275
                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_50 b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52065300
                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_51 b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52065325
                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_52 b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52065350
                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_53 b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52065375
                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_54 b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52065400
                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_55 b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52065425
                                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_56 b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52065450
                                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_57 b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52065475
                                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_58 b hb (by omega) hk18
                                      ·
                                        exact Richstein2001.segmented_sieve_block_witnesses_warzone_59 b hb (by omega) (by omega)
