-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s20b
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-19T05:55:15.816958+00:00
-- url     : https://prove2.me/submissions/3205b430-f697-489c-8835-da429a66a477

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_74.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0476b
import Theorems.hex_31.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0477b
import Theorems.hex_a3.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0478b
import Theorems.hex_3b.hex_30.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0479b
import Theorems.hex_dc.hex_26.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0480b
import Theorems.hex_03.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0481b
import Theorems.hex_0b.hex_7c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0482b
import Theorems.hex_0e.hex_67.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0483b
import Theorems.hex_6f.hex_d6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0484b
import Theorems.hex_b5.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0485b
import Theorems.hex_e9.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0486b
import Theorems.hex_3e.hex_46.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0487b
import Theorems.hex_24.hex_9d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0488b
import Theorems.hex_bc.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0489b
import Theorems.hex_5c.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0490b
import Theorems.hex_d0.hex_21.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0491b
import Theorems.hex_18.hex_3d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0492b
import Theorems.hex_69.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0493b
import Theorems.hex_c7.hex_05.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0494b
import Theorems.hex_63.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0495b
import Theorems.hex_29.hex_3d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0496b
import Theorems.hex_31.hex_50.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0497b
import Theorems.hex_cd.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0498b
import Theorems.hex_d0.hex_f8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0499b
import Theorems.hex_a0.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0500b

set_option maxRecDepth 200000
theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52169500 <= b) (hhi : b < 52170000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  by_cases hk0 : b < 52169520
  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0476b b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52169540
    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0477b b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52169560
      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0478b b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52169580
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0479b b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52169600
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0480b b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52169620
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0481b b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52169640
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0482b b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52169660
                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0483b b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52169680
                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0484b b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52169700
                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0485b b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52169720
                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0486b b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52169740
                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0487b b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52169760
                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0488b b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52169780
                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0489b b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52169800
                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0490b b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52169820
                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0491b b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52169840
                                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0492b b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52169860
                                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0493b b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52169880
                                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0494b b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52169900
                                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0495b b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52169920
                                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0496b b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52169940
                                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0497b b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52169960
                                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0498b b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52169980
                                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0499b b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0500b b hb (by omega) (by omega)
