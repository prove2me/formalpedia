-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_28
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:00:01.521954+00:00
-- url     : https://prove2.me/submissions/04175064-10f8-4876-b11c-a4b41e22230a

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_e7.hex_9f.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_28_b52999700
import Theorems.hex_c8.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_28_b52999701
import Theorems.hex_dc.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_28_b52999702
import Theorems.hex_b3.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_28_b52999703
import Theorems.hex_e8.hex_eb.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_28_b52999704
import Theorems.hex_8d.hex_54.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_28_b52999705
import Theorems.hex_b8.hex_02.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_28_b52999706
import Theorems.hex_70.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_28_b52999707
import Theorems.hex_c9.hex_e5.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_28_b52999708
import Theorems.hex_df.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_28_b52999709
import Theorems.hex_a6.hex_e6.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_28_b52999710
import Theorems.hex_a0.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_28_b52999711
import Theorems.hex_ac.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_28_b52999712
import Theorems.hex_e7.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_28_b52999713
import Theorems.hex_95.hex_c3.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_28_b52999714
import Theorems.hex_65.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_28_b52999715
import Theorems.hex_66.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_28_b52999716
import Theorems.hex_22.hex_02.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_28_b52999717
import Theorems.hex_14.hex_78.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_28_b52999718
import Theorems.hex_c9.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_28_b52999719
import Theorems.hex_2b.hex_23.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_28_b52999720
import Theorems.hex_f3.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_28_b52999721
import Theorems.hex_9f.hex_60.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_28_b52999722
import Theorems.hex_e0.hex_9c.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_28_b52999723
import Theorems.hex_06.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_28_b52999724

set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

open scoped BigOperators Classical

theorem solution
    (b : Nat) (hb : b < 400000001)
    (hlo : 52999700 <= b) (hhi : b < 52999725) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
        n = p + q := by
  by_cases hk0 : b < 52999701
  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_28_b52999700 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52999702
    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_28_b52999701 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52999703
      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_28_b52999702 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52999704
        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_28_b52999703 b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52999705
          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_28_b52999704 b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52999706
            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_28_b52999705 b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52999707
              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_28_b52999706 b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52999708
                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_28_b52999707 b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52999709
                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_28_b52999708 b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52999710
                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_28_b52999709 b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52999711
                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_28_b52999710 b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52999712
                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_28_b52999711 b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52999713
                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_28_b52999712 b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52999714
                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_28_b52999713 b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52999715
                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_28_b52999714 b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52999716
                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_28_b52999715 b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52999717
                                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_28_b52999716 b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52999718
                                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_28_b52999717 b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52999719
                                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_28_b52999718 b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52999720
                                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_28_b52999719 b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52999721
                                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_28_b52999720 b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52999722
                                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_28_b52999721 b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52999723
                                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_28_b52999722 b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52999724
                                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_28_b52999723 b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_warzone_28_b52999724 b hb (by omega) (by omega)
