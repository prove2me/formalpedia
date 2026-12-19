-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s08b
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-19T04:51:14.32063+00:00
-- url     : https://prove2.me/submissions/d00aa77d-b27e-4e9f-9866-0c12a483b1f6

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_d0.hex_34.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0176b
import Theorems.hex_05.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0177b
import Theorems.hex_32.hex_8e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0178b
import Theorems.hex_26.hex_c9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0179b
import Theorems.hex_3e.hex_f3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0180b
import Theorems.hex_2e.hex_02.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0181b
import Theorems.hex_3b.hex_fb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0182b
import Theorems.hex_cb.hex_cd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0183b
import Theorems.hex_c9.hex_3d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0184b
import Theorems.hex_68.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0185b
import Theorems.hex_e1.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0186b
import Theorems.hex_71.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0187b
import Theorems.hex_b9.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0188b
import Theorems.hex_ee.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0189b
import Theorems.hex_65.hex_3d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0190b
import Theorems.hex_23.hex_9d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0191b
import Theorems.hex_b3.hex_fb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0192b
import Theorems.hex_e3.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0193b
import Theorems.hex_75.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0194b
import Theorems.hex_86.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0195b
import Theorems.hex_2c.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0196b
import Theorems.hex_eb.hex_21.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0197b
import Theorems.hex_19.hex_d1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0198b
import Theorems.hex_9e.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0199b
import Theorems.hex_80.hex_0b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0200b

set_option maxRecDepth 200000
theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52163500 <= b) (hhi : b < 52164000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  by_cases hk0 : b < 52163520
  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0176b b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52163540
    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0177b b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52163560
      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0178b b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52163580
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0179b b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52163600
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0180b b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52163620
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0181b b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52163640
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0182b b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52163660
                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0183b b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52163680
                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0184b b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52163700
                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0185b b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52163720
                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0186b b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52163740
                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0187b b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52163760
                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0188b b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52163780
                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0189b b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52163800
                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0190b b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52163820
                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0191b b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52163840
                                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0192b b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52163860
                                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0193b b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52163880
                                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0194b b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52163900
                                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0195b b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52163920
                                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0196b b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52163940
                                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0197b b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52163960
                                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0198b b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52163980
                                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0199b b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0200b b hb (by omega) (by omega)
