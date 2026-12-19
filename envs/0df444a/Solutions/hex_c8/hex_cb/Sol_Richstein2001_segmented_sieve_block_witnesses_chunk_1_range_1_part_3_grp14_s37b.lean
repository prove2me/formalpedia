-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_s37b
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-19T01:51:41.379762+00:00
-- url     : https://prove2.me/submissions/b4b459de-fd45-4fe7-8fbd-9d21bfaed2d8

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_9d.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0901
import Theorems.hex_5a.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0902
import Theorems.hex_5c.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0903
import Theorems.hex_2c.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0904
import Theorems.hex_26.hex_a3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0905
import Theorems.hex_de.hex_c3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0906
import Theorems.hex_9e.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0907
import Theorems.hex_83.hex_5b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0908
import Theorems.hex_65.hex_17.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0909
import Theorems.hex_bb.hex_02.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0910
import Theorems.hex_e6.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0911
import Theorems.hex_69.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0912
import Theorems.hex_b9.hex_e0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0913
import Theorems.hex_f1.hex_e1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0914
import Theorems.hex_d1.hex_39.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0915
import Theorems.hex_29.hex_90.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0916
import Theorems.hex_c1.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0917
import Theorems.hex_f5.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0918
import Theorems.hex_f9.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0919
import Theorems.hex_8f.hex_f8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0920
import Theorems.hex_f8.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0921
import Theorems.hex_9f.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0922
import Theorems.hex_3e.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0923
import Theorems.hex_98.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0924
import Theorems.hex_81.hex_e6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0925

set_option maxRecDepth 200000
theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52538000 <= b) (hhi : b < 52538500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  by_cases hk0 : b < 52538020
  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0901 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52538040
    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0902 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52538060
      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0903 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52538080
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0904 b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52538100
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0905 b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52538120
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0906 b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52538140
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0907 b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52538160
                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0908 b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52538180
                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0909 b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52538200
                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0910 b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52538220
                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0911 b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52538240
                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0912 b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52538260
                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0913 b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52538280
                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0914 b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52538300
                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0915 b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52538320
                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0916 b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52538340
                                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0917 b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52538360
                                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0918 b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52538380
                                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0919 b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52538400
                                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0920 b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52538420
                                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0921 b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52538440
                                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0922 b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52538460
                                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0923 b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52538480
                                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0924 b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0925 b hb (by omega) (by omega)
