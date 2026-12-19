-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_s64b
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-19T02:42:14.820452+00:00
-- url     : https://prove2.me/submissions/a03a6dd8-f32c-4bd5-bb30-4bfabc408c86

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_fe.hex_eb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1576b
import Theorems.hex_ad.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1577b
import Theorems.hex_7b.hex_c9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1578b
import Theorems.hex_66.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1579b
import Theorems.hex_20.hex_41.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1580b
import Theorems.hex_06.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1581b
import Theorems.hex_5c.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1582b
import Theorems.hex_19.hex_58.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1583b
import Theorems.hex_29.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1584b
import Theorems.hex_13.hex_e5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1585b
import Theorems.hex_a5.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1586b
import Theorems.hex_a5.hex_88.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1587b
import Theorems.hex_33.hex_3f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1588b
import Theorems.hex_8b.hex_56.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1589b
import Theorems.hex_cf.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1590b
import Theorems.hex_73.hex_46.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1591b
import Theorems.hex_9d.hex_58.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1592b
import Theorems.hex_97.hex_e3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1593b
import Theorems.hex_c1.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1594b_h1
import Theorems.hex_5a.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1594b_h2
import Theorems.hex_2b.hex_91.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1595b
import Theorems.hex_37.hex_38.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1596b
import Theorems.hex_85.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1597b
import Theorems.hex_88.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1598b
import Theorems.hex_04.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1599b
import Theorems.hex_74.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1600b

set_option maxRecDepth 200000
theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52151500 <= b) (hhi : b < 52152000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  by_cases hk0 : b < 52151520
  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1576b b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52151540
    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1577b b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52151560
      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1578b b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52151580
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1579b b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52151600
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1580b b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52151620
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1581b b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52151640
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1582b b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52151660
                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1583b b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52151680
                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1584b b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52151700
                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1585b b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52151720
                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1586b b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52151740
                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1587b b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52151760
                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1588b b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52151780
                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1589b b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52151800
                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1590b b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52151820
                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1591b b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52151840
                                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1592b b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52151860
                                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1593b b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52151870
                                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1594b_h1 b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52151880
                                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1594b_h2 b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52151900
                                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1595b b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52151920
                                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1596b b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52151940
                                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1597b b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52151960
                                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1598b b hb (by omega) hk23
                                                ·
                                                  by_cases hk24 : b < 52151980
                                                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1599b b hb (by omega) hk24
                                                  ·
                                                    exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1600b b hb (by omega) (by omega)
