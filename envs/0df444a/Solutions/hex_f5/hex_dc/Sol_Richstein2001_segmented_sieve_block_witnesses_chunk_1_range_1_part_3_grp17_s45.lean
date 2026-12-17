-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_s45
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-17T17:08:07.78713+00:00
-- url     : https://prove2.me/submissions/8cd7f25e-0a62-4af1-923e-d18df700cf57

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_ab.hex_ff.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1101
import Theorems.hex_9b.hex_43.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1102b
import Theorems.hex_12.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1103b
import Theorems.hex_86.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1104b
import Theorems.hex_9f.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1105
import Theorems.hex_4f.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1106
import Theorems.hex_5d.hex_f8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1107
import Theorems.hex_f8.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1108
import Theorems.hex_ef.hex_21.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1109
import Theorems.hex_60.hex_11.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1110
import Theorems.hex_35.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1111
import Theorems.hex_68.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1112
import Theorems.hex_1c.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1113
import Theorems.hex_74.hex_98.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1114
import Theorems.hex_36.hex_34.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1115
import Theorems.hex_f3.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1116
import Theorems.hex_fd.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1117
import Theorems.hex_d9.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1118
import Theorems.hex_66.hex_34.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1119
import Theorems.hex_b3.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1120
import Theorems.hex_7d.hex_3b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1121
import Theorems.hex_c3.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1122
import Theorems.hex_92.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1123
import Theorems.hex_5e.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1124
import Theorems.hex_b4.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1125

set_option maxRecDepth 200000
theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52662000 <= b) (hhi : b < 52662500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  by_cases hk0 : b < 52662020
  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1101 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52662040
    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1102b b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52662060
      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1103b b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52662080
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1104b b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52662100
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1105 b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52662120
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1106 b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52662140
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1107 b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52662160
                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1108 b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52662180
                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1109 b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52662200
                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1110 b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52662220
                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1111 b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52662240
                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1112 b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52662260
                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1113 b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52662280
                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1114 b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52662300
                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1115 b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52662320
                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1116 b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52662340
                                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1117 b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52662360
                                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1118 b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52662380
                                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1119 b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52662400
                                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1120 b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52662420
                                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1121 b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52662440
                                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1122 b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52662460
                                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1123 b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52662480
                                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1124 b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1125 b hb (by omega) (by omega)
