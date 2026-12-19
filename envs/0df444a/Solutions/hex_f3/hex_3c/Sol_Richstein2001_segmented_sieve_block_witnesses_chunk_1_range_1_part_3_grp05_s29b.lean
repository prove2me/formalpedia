-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s29b
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-19T07:22:08.025862+00:00
-- url     : https://prove2.me/submissions/90946cae-26c3-4f59-be63-02faf5b3b77c

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_05.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0701b
import Theorems.hex_87.hex_57.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0702b
import Theorems.hex_93.hex_c5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0703b
import Theorems.hex_c8.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0704b
import Theorems.hex_bd.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0705b
import Theorems.hex_1d.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0706b
import Theorems.hex_ec.hex_70.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0707b
import Theorems.hex_61.hex_56.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0708b
import Theorems.hex_35.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0709b
import Theorems.hex_93.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0710b
import Theorems.hex_84.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0711b
import Theorems.hex_7b.hex_c2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0712b
import Theorems.hex_e4.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0713b
import Theorems.hex_44.hex_e3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0714b
import Theorems.hex_1d.hex_2c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0715b
import Theorems.hex_25.hex_c4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0716b
import Theorems.hex_ed.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0717b
import Theorems.hex_4a.hex_c3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0718b
import Theorems.hex_33.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0719b
import Theorems.hex_5a.hex_e1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0720b_h1
import Theorems.hex_b9.hex_5b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0720b_h2
import Theorems.hex_0c.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0721b
import Theorems.hex_07.hex_d0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0722b
import Theorems.hex_65.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0723b
import Theorems.hex_66.hex_c0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0724b
import Theorems.hex_1e.hex_56.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0725b

set_option maxRecDepth 200000
theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52174000 <= b) (hhi : b < 52174500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  by_cases hk0 : b < 52174020
  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0701b b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52174040
    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0702b b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52174060
      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0703b b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52174080
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0704b b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52174100
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0705b b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52174120
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0706b b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52174140
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0707b b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52174160
                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0708b b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52174180
                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0709b b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52174200
                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0710b b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52174220
                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0711b b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52174240
                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0712b b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52174260
                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0713b b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52174280
                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0714b b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52174300
                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0715b b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52174320
                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0716b b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52174340
                                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0717b b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52174360
                                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0718b b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52174380
                                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0719b b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52174390
                                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0720b_h1 b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52174400
                                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0720b_h2 b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52174420
                                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0721b b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52174440
                                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0722b b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52174460
                                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0723b b hb (by omega) hk23
                                                ·
                                                  by_cases hk24 : b < 52174480
                                                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0724b b hb (by omega) hk24
                                                  ·
                                                    exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0725b b hb (by omega) (by omega)
