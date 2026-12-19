-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-19T13:52:44.131655+00:00
-- url     : https://prove2.me/submissions/1e358132-acca-4d2a-8d76-47efd3114f95
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_00.hex_f8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s01b
import Theorems.hex_25.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s02b
import Theorems.hex_07.hex_08.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s03b
import Theorems.hex_67.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s04b
import Theorems.hex_ea.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s05b
import Theorems.hex_17.hex_f8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s06b
import Theorems.hex_55.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s07b
import Theorems.hex_f5.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s08b
import Theorems.hex_f5.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s09b
import Theorems.hex_83.hex_90.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s10b
import Theorems.hex_04.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s11b
import Theorems.hex_e8.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s12b
import Theorems.hex_ed.hex_21.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s13b
import Theorems.hex_3f.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s14b
import Theorems.hex_bc.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s15b
import Theorems.hex_ec.hex_f8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s16b
import Theorems.hex_f9.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s17b
import Theorems.hex_b6.hex_2e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s18b
import Theorems.hex_6a.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s19b
import Theorems.hex_c5.hex_9d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s20b
import Theorems.hex_f9.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s21b
import Theorems.hex_a0.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s22b
import Theorems.hex_04.hex_50.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s23b
import Theorems.hex_04.hex_c5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s24b
import Theorems.hex_c6.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s25b
import Theorems.hex_49.hex_69.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s26b
import Theorems.hex_5b.hex_92.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s27b
import Theorems.hex_22.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s28b
import Theorems.hex_de.hex_5a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s29b
import Theorems.hex_d5.hex_f3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s30b
import Theorems.hex_af.hex_1b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s31b
import Theorems.hex_ed.hex_b3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s32b
import Theorems.hex_19.hex_df.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s33b
import Theorems.hex_cf.hex_21.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s34b
import Theorems.hex_84.hex_30.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s35b
import Theorems.hex_ef.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s36b
import Theorems.hex_07.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s37b
import Theorems.hex_be.hex_29.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s38b
import Theorems.hex_6e.hex_39.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s39b
import Theorems.hex_e3.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s40b
import Theorems.hex_32.hex_ec.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s41b
import Theorems.hex_99.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s42b
import Theorems.hex_2e.hex_bb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s43b
import Theorems.hex_f2.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s44b
import Theorems.hex_a2.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s45b
import Theorems.hex_a5.hex_3f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s46b
import Theorems.hex_fb.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s47b
import Theorems.hex_7e.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s48b
import Theorems.hex_94.hex_c5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s49b
import Theorems.hex_ed.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s50b
import Theorems.hex_3e.hex_7e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s51b
import Theorems.hex_b4.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s52b
import Theorems.hex_c1.hex_c9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s53b
import Theorems.hex_2a.hex_7b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s54b
import Theorems.hex_6e.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s55b
import Theorems.hex_01.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s56b
import Theorems.hex_de.hex_e1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s57b
import Theorems.hex_f6.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s58b
import Theorems.hex_88.hex_08.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s59b
import Theorems.hex_09.hex_1b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s60b
import Theorems.hex_27.hex_03.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s61b
import Theorems.hex_30.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s62b
import Theorems.hex_ef.hex_e5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s63b
import Theorems.hex_5d.hex_58.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s64b
import Theorems.hex_93.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s65b
import Theorems.hex_4b.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s66b
import Theorems.hex_5e.hex_7c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s67b
import Theorems.hex_f5.hex_7b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s68b
import Theorems.hex_f8.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s69b
import Theorems.hex_5d.hex_56.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s70b
import Theorems.hex_ff.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s71b
import Theorems.hex_b6.hex_ee.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s72b
import Theorems.hex_6e.hex_58.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s73b
import Theorems.hex_a5.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s74b
import Theorems.hex_c0.hex_66.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s75b
import Theorems.hex_7b.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s76b
import Theorems.hex_92.hex_e9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s77b
import Theorems.hex_5d.hex_56.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s78b
import Theorems.hex_58.hex_5a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s79b
import Theorems.hex_c4.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s80b

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08` (blocks [52280000, 52320000)) to 80 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52280000 <= b) (hhi : b < 52320000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52300000 with h39 | h39
  · rcases Nat.lt_or_ge b 52290000 with h19 | h19
    · rcases Nat.lt_or_ge b 52285000 with h9 | h9
      · rcases Nat.lt_or_ge b 52282500 with h4 | h4
        · rcases Nat.lt_or_ge b 52281500 with h2 | h2
          · rcases Nat.lt_or_ge b 52281000 with h1 | h1
            · rcases Nat.lt_or_ge b 52280500 with h0 | h0
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s01b b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s02b b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s03b b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52282000 with h3 | h3
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s04b b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s05b b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52284000 with h7 | h7
          · rcases Nat.lt_or_ge b 52283500 with h6 | h6
            · rcases Nat.lt_or_ge b 52283000 with h5 | h5
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s06b b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s07b b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s08b b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52284500 with h8 | h8
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s09b b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s10b b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52287500 with h14 | h14
        · rcases Nat.lt_or_ge b 52286500 with h12 | h12
          · rcases Nat.lt_or_ge b 52286000 with h11 | h11
            · rcases Nat.lt_or_ge b 52285500 with h10 | h10
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s11b b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s12b b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s13b b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52287000 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s14b b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s15b b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52289000 with h17 | h17
          · rcases Nat.lt_or_ge b 52288500 with h16 | h16
            · rcases Nat.lt_or_ge b 52288000 with h15 | h15
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s16b b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s17b b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s18b b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52289500 with h18 | h18
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s19b b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s20b b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52295000 with h29 | h29
      · rcases Nat.lt_or_ge b 52292500 with h24 | h24
        · rcases Nat.lt_or_ge b 52291500 with h22 | h22
          · rcases Nat.lt_or_ge b 52291000 with h21 | h21
            · rcases Nat.lt_or_ge b 52290500 with h20 | h20
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s21b b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s22b b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s23b b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52292000 with h23 | h23
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s24b b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s25b b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52294000 with h27 | h27
          · rcases Nat.lt_or_ge b 52293500 with h26 | h26
            · rcases Nat.lt_or_ge b 52293000 with h25 | h25
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s26b b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s27b b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s28b b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52294500 with h28 | h28
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s29b b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s30b b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52297500 with h34 | h34
        · rcases Nat.lt_or_ge b 52296500 with h32 | h32
          · rcases Nat.lt_or_ge b 52296000 with h31 | h31
            · rcases Nat.lt_or_ge b 52295500 with h30 | h30
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s31b b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s32b b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s33b b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52297000 with h33 | h33
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s34b b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s35b b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52299000 with h37 | h37
          · rcases Nat.lt_or_ge b 52298500 with h36 | h36
            · rcases Nat.lt_or_ge b 52298000 with h35 | h35
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s36b b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s37b b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s38b b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52299500 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s39b b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s40b b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52310000 with h59 | h59
    · rcases Nat.lt_or_ge b 52305000 with h49 | h49
      · rcases Nat.lt_or_ge b 52302500 with h44 | h44
        · rcases Nat.lt_or_ge b 52301500 with h42 | h42
          · rcases Nat.lt_or_ge b 52301000 with h41 | h41
            · rcases Nat.lt_or_ge b 52300500 with h40 | h40
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s41b b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s42b b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s43b b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52302000 with h43 | h43
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s44b b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s45b b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52304000 with h47 | h47
          · rcases Nat.lt_or_ge b 52303500 with h46 | h46
            · rcases Nat.lt_or_ge b 52303000 with h45 | h45
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s46b b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s47b b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s48b b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52304500 with h48 | h48
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s49b b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s50b b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52307500 with h54 | h54
        · rcases Nat.lt_or_ge b 52306500 with h52 | h52
          · rcases Nat.lt_or_ge b 52306000 with h51 | h51
            · rcases Nat.lt_or_ge b 52305500 with h50 | h50
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s51b b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s52b b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s53b b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52307000 with h53 | h53
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s54b b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s55b b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52309000 with h57 | h57
          · rcases Nat.lt_or_ge b 52308500 with h56 | h56
            · rcases Nat.lt_or_ge b 52308000 with h55 | h55
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s56b b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s57b b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s58b b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52309500 with h58 | h58
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s59b b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s60b b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52315000 with h69 | h69
      · rcases Nat.lt_or_ge b 52312500 with h64 | h64
        · rcases Nat.lt_or_ge b 52311500 with h62 | h62
          · rcases Nat.lt_or_ge b 52311000 with h61 | h61
            · rcases Nat.lt_or_ge b 52310500 with h60 | h60
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s61b b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s62b b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s63b b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52312000 with h63 | h63
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s64b b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s65b b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52314000 with h67 | h67
          · rcases Nat.lt_or_ge b 52313500 with h66 | h66
            · rcases Nat.lt_or_ge b 52313000 with h65 | h65
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s66b b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s67b b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s68b b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52314500 with h68 | h68
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s69b b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s70b b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52317500 with h74 | h74
        · rcases Nat.lt_or_ge b 52316500 with h72 | h72
          · rcases Nat.lt_or_ge b 52316000 with h71 | h71
            · rcases Nat.lt_or_ge b 52315500 with h70 | h70
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s71b b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s72b b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s73b b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52317000 with h73 | h73
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s74b b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s75b b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52319000 with h77 | h77
          · rcases Nat.lt_or_ge b 52318500 with h76 | h76
            · rcases Nat.lt_or_ge b 52318000 with h75 | h75
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s76b b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s77b b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s78b b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52319500 with h78 | h78
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s79b b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s80b b hb (by omega) (by omega)
