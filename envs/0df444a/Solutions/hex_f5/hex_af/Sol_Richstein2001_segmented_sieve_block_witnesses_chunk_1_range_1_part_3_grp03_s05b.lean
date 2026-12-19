-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_s05b
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-18T12:38:20.815742+00:00
-- url     : https://prove2.me/submissions/74ebe44a-725d-4a3f-b0d1-b57d29852f32

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_2d.hex_78.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0101
import Theorems.hex_88.hex_34.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0102
import Theorems.hex_7a.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0103
import Theorems.hex_38.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0104
import Theorems.hex_86.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0105
import Theorems.hex_bf.hex_5e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0106
import Theorems.hex_3e.hex_2b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0107
import Theorems.hex_7f.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0108
import Theorems.hex_7f.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0109
import Theorems.hex_dc.hex_48.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0110
import Theorems.hex_37.hex_c4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0111
import Theorems.hex_6d.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0112
import Theorems.hex_81.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0113
import Theorems.hex_fe.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0114
import Theorems.hex_c5.hex_c6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0115
import Theorems.hex_b3.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0116
import Theorems.hex_aa.hex_f3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0117
import Theorems.hex_e6.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0118
import Theorems.hex_03.hex_76.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0119
import Theorems.hex_4b.hex_0a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0120
import Theorems.hex_21.hex_f6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0121
import Theorems.hex_e1.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0122
import Theorems.hex_4f.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0123
import Theorems.hex_9e.hex_41.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0124
import Theorems.hex_c4.hex_3f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0125

set_option maxRecDepth 200000
theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52082000 <= b) (hhi : b < 52082500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  by_cases hk0 : b < 52082020
  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0101 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52082040
    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0102 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52082060
      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0103 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52082080
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0104 b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52082100
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0105 b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52082120
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0106 b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52082140
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0107 b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52082160
                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0108 b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52082180
                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0109 b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52082200
                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0110 b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52082220
                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0111 b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52082240
                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0112 b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52082260
                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0113 b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52082280
                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0114 b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52082300
                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0115 b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52082320
                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0116 b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52082340
                                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0117 b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52082360
                                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0118 b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52082380
                                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0119 b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52082400
                                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0120 b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52082420
                                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0121 b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52082440
                                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0122 b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52082460
                                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0123 b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52082480
                                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0124 b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0125 b hb (by omega) (by omega)
