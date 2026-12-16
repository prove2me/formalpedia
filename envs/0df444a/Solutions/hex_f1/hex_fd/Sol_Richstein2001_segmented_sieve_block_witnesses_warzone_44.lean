-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_44
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:35:33.539812+00:00
-- url     : https://prove2.me/submissions/b5ed01dc-f5a1-46b3-ab67-7c0f0cec4619

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_96.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_44_b52065100
import Theorems.hex_1e.hex_bf.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_44_b52065101
import Theorems.hex_a0.hex_07.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_44_b52065102
import Theorems.hex_82.hex_c0.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_44_b52065103
import Theorems.hex_0d.hex_52.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_44_b52065104
import Theorems.hex_c5.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_44_b52065105
import Theorems.hex_ab.hex_27.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_44_b52065106
import Theorems.hex_b3.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_44_b52065107
import Theorems.hex_ad.hex_e2.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_44_b52065108
import Theorems.hex_b0.hex_60.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_44_b52065109
import Theorems.hex_c4.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_44_b52065110
import Theorems.hex_b7.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_44_b52065111
import Theorems.hex_ec.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_44_b52065112
import Theorems.hex_1c.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_44_b52065113
import Theorems.hex_0a.hex_ca.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_44_b52065114
import Theorems.hex_24.hex_0a.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_44_b52065115
import Theorems.hex_71.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_44_b52065116
import Theorems.hex_e9.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_44_b52065117
import Theorems.hex_3d.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_44_b52065118
import Theorems.hex_6d.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_44_b52065119
import Theorems.hex_fc.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_44_b52065120
import Theorems.hex_8e.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_44_b52065121
import Theorems.hex_4d.hex_2e.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_44_b52065122
import Theorems.hex_33.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_44_b52065123
import Theorems.hex_4f.hex_3b.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_44_b52065124

set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

open scoped BigOperators Classical

theorem solution
    (b : Nat) (hb : b < 400000001)
    (hlo : 52065100 <= b) (hhi : b < 52065125) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
        n = p + q := by
  by_cases hk0 : b < 52065101
  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_44_b52065100 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52065102
    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_44_b52065101 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52065103
      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_44_b52065102 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52065104
        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_44_b52065103 b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52065105
          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_44_b52065104 b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52065106
            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_44_b52065105 b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52065107
              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_44_b52065106 b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52065108
                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_44_b52065107 b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52065109
                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_44_b52065108 b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52065110
                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_44_b52065109 b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52065111
                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_44_b52065110 b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52065112
                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_44_b52065111 b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52065113
                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_44_b52065112 b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52065114
                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_44_b52065113 b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52065115
                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_44_b52065114 b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52065116
                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_44_b52065115 b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52065117
                                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_44_b52065116 b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52065118
                                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_44_b52065117 b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52065119
                                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_44_b52065118 b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52065120
                                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_44_b52065119 b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52065121
                                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_44_b52065120 b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52065122
                                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_44_b52065121 b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52065123
                                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_44_b52065122 b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52065124
                                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_44_b52065123 b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_warzone_44_b52065124 b hb (by omega) (by omega)
