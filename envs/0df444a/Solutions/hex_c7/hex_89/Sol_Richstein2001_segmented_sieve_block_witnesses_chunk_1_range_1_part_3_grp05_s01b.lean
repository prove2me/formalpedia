-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s01b
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-19T07:59:44.081758+00:00
-- url     : https://prove2.me/submissions/75afbf2f-4ef0-4634-ac6d-c444ea1220c4

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_eb.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0001b
import Theorems.hex_67.hex_9f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0002b
import Theorems.hex_e3.hex_02.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0003b
import Theorems.hex_40.hex_60.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0004b
import Theorems.hex_fc.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0005b
import Theorems.hex_90.hex_4d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0006b
import Theorems.hex_7a.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0007b
import Theorems.hex_03.hex_76.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0008b
import Theorems.hex_d2.hex_ef.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0009b
import Theorems.hex_28.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0010b
import Theorems.hex_ad.hex_47.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0011b
import Theorems.hex_7f.hex_b0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0012b
import Theorems.hex_94.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0013b
import Theorems.hex_92.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_14b_h1
import Theorems.hex_55.hex_4c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_14b_h2
import Theorems.hex_7c.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0015b
import Theorems.hex_59.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0016b
import Theorems.hex_6b.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0017b
import Theorems.hex_1a.hex_f6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0018b
import Theorems.hex_9d.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0019b
import Theorems.hex_aa.hex_0a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0020b
import Theorems.hex_ea.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0021b
import Theorems.hex_b2.hex_ea.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0022b
import Theorems.hex_3c.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0023b
import Theorems.hex_6d.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0024b
import Theorems.hex_a7.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0025b

set_option maxRecDepth 200000
theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52160000 <= b) (hhi : b < 52160500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  by_cases hk0 : b < 52160020
  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0001b b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52160040
    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0002b b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52160060
      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0003b b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52160080
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0004b b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52160100
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0005b b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52160120
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0006b b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52160140
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0007b b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52160160
                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0008b b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52160180
                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0009b b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52160200
                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0010b b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52160220
                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0011b b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52160240
                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0012b b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52160260
                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0013b b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52160270
                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_14b_h1 b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52160280
                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_14b_h2 b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52160300
                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0015b b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52160320
                                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0016b b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52160340
                                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0017b b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52160360
                                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0018b b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52160380
                                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0019b b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52160400
                                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0020b b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52160420
                                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0021b b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52160440
                                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0022b b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52160460
                                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0023b b hb (by omega) hk23
                                                ·
                                                  by_cases hk24 : b < 52160480
                                                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0024b b hb (by omega) hk24
                                                  ·
                                                    exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0025b b hb (by omega) (by omega)
