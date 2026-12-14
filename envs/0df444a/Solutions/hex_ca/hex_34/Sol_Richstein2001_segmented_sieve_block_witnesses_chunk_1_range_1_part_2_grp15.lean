-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-13T23:29:42.231482+00:00
-- url     : https://prove2.me/submissions/8a157548-6da1-4ea5-94bb-171e2ef4660a
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_39.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s01
import Theorems.hex_67.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s02
import Theorems.hex_c8.hex_3d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s03
import Theorems.hex_68.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s04
import Theorems.hex_ce.hex_57.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s05
import Theorems.hex_12.hex_ea.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s06
import Theorems.hex_7c.hex_95.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s07
import Theorems.hex_7a.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s08
import Theorems.hex_4d.hex_fc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s09
import Theorems.hex_de.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s10
import Theorems.hex_28.hex_90.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s11
import Theorems.hex_99.hex_3d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s12
import Theorems.hex_6e.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s13
import Theorems.hex_01.hex_60.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s14
import Theorems.hex_5e.hex_d0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s15
import Theorems.hex_5e.hex_c9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s16
import Theorems.hex_6a.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s17
import Theorems.hex_5d.hex_5d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s18
import Theorems.hex_0b.hex_33.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s19
import Theorems.hex_0d.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s20
import Theorems.hex_dd.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s21
import Theorems.hex_b1.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s22
import Theorems.hex_22.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s23
import Theorems.hex_b0.hex_5e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s24
import Theorems.hex_d9.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s25
import Theorems.hex_46.hex_07.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s26
import Theorems.hex_de.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s27
import Theorems.hex_72.hex_11.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s28
import Theorems.hex_49.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s29
import Theorems.hex_7d.hex_5a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s30
import Theorems.hex_08.hex_5e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s31
import Theorems.hex_20.hex_52.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s32
import Theorems.hex_98.hex_09.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s33
import Theorems.hex_31.hex_58.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s34
import Theorems.hex_e4.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s35
import Theorems.hex_b0.hex_22.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s36
import Theorems.hex_28.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s37
import Theorems.hex_c5.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s38
import Theorems.hex_00.hex_fc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s39
import Theorems.hex_a9.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s40
import Theorems.hex_62.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s41
import Theorems.hex_7a.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s42
import Theorems.hex_20.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s43
import Theorems.hex_c7.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s44
import Theorems.hex_d5.hex_c4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s45
import Theorems.hex_17.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s46
import Theorems.hex_31.hex_47.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s47
import Theorems.hex_88.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s48
import Theorems.hex_ae.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s49
import Theorems.hex_a7.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s50
import Theorems.hex_58.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s51
import Theorems.hex_e8.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s52
import Theorems.hex_71.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s53
import Theorems.hex_1f.hex_b3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s54
import Theorems.hex_09.hex_00.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s55
import Theorems.hex_e9.hex_fb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s56
import Theorems.hex_19.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s57
import Theorems.hex_9a.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s58
import Theorems.hex_fd.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s59
import Theorems.hex_e6.hex_92.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s60
import Theorems.hex_a3.hex_34.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s61
import Theorems.hex_f5.hex_3f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s62
import Theorems.hex_d7.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s63
import Theorems.hex_74.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s64
import Theorems.hex_4d.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s65
import Theorems.hex_38.hex_5d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s66
import Theorems.hex_40.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s67
import Theorems.hex_13.hex_34.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s68
import Theorems.hex_53.hex_5d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s69
import Theorems.hex_94.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s70
import Theorems.hex_fb.hex_0b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s71
import Theorems.hex_ad.hex_3e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s72
import Theorems.hex_10.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s73
import Theorems.hex_20.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s74
import Theorems.hex_c9.hex_e9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s75
import Theorems.hex_30.hex_e2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s76
import Theorems.hex_b7.hex_7c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s77
import Theorems.hex_f6.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s78
import Theorems.hex_b6.hex_7e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s79
import Theorems.hex_80.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s80

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15` (blocks [51560000, 51600000)) to 80 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51560000 <= b) (hhi : b < 51600000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 51580000 with h39 | h39
  · rcases Nat.lt_or_ge b 51570000 with h19 | h19
    · rcases Nat.lt_or_ge b 51565000 with h9 | h9
      · rcases Nat.lt_or_ge b 51562500 with h4 | h4
        · rcases Nat.lt_or_ge b 51561500 with h2 | h2
          · rcases Nat.lt_or_ge b 51561000 with h1 | h1
            · rcases Nat.lt_or_ge b 51560500 with h0 | h0
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s01 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s02 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s03 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51562000 with h3 | h3
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s04 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s05 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51564000 with h7 | h7
          · rcases Nat.lt_or_ge b 51563500 with h6 | h6
            · rcases Nat.lt_or_ge b 51563000 with h5 | h5
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s06 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s07 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s08 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51564500 with h8 | h8
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s09 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s10 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51567500 with h14 | h14
        · rcases Nat.lt_or_ge b 51566500 with h12 | h12
          · rcases Nat.lt_or_ge b 51566000 with h11 | h11
            · rcases Nat.lt_or_ge b 51565500 with h10 | h10
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s11 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s12 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s13 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51567000 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s14 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s15 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51569000 with h17 | h17
          · rcases Nat.lt_or_ge b 51568500 with h16 | h16
            · rcases Nat.lt_or_ge b 51568000 with h15 | h15
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s16 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s17 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s18 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51569500 with h18 | h18
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s19 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s20 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51575000 with h29 | h29
      · rcases Nat.lt_or_ge b 51572500 with h24 | h24
        · rcases Nat.lt_or_ge b 51571500 with h22 | h22
          · rcases Nat.lt_or_ge b 51571000 with h21 | h21
            · rcases Nat.lt_or_ge b 51570500 with h20 | h20
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s21 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s22 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s23 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51572000 with h23 | h23
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s24 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s25 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51574000 with h27 | h27
          · rcases Nat.lt_or_ge b 51573500 with h26 | h26
            · rcases Nat.lt_or_ge b 51573000 with h25 | h25
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s26 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s27 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s28 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51574500 with h28 | h28
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s29 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s30 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51577500 with h34 | h34
        · rcases Nat.lt_or_ge b 51576500 with h32 | h32
          · rcases Nat.lt_or_ge b 51576000 with h31 | h31
            · rcases Nat.lt_or_ge b 51575500 with h30 | h30
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s31 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s32 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s33 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51577000 with h33 | h33
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s34 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s35 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51579000 with h37 | h37
          · rcases Nat.lt_or_ge b 51578500 with h36 | h36
            · rcases Nat.lt_or_ge b 51578000 with h35 | h35
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s36 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s37 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s38 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51579500 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s39 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s40 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 51590000 with h59 | h59
    · rcases Nat.lt_or_ge b 51585000 with h49 | h49
      · rcases Nat.lt_or_ge b 51582500 with h44 | h44
        · rcases Nat.lt_or_ge b 51581500 with h42 | h42
          · rcases Nat.lt_or_ge b 51581000 with h41 | h41
            · rcases Nat.lt_or_ge b 51580500 with h40 | h40
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s41 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s42 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s43 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51582000 with h43 | h43
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s44 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s45 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51584000 with h47 | h47
          · rcases Nat.lt_or_ge b 51583500 with h46 | h46
            · rcases Nat.lt_or_ge b 51583000 with h45 | h45
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s46 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s47 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s48 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51584500 with h48 | h48
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s49 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s50 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51587500 with h54 | h54
        · rcases Nat.lt_or_ge b 51586500 with h52 | h52
          · rcases Nat.lt_or_ge b 51586000 with h51 | h51
            · rcases Nat.lt_or_ge b 51585500 with h50 | h50
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s51 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s52 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s53 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51587000 with h53 | h53
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s54 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s55 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51589000 with h57 | h57
          · rcases Nat.lt_or_ge b 51588500 with h56 | h56
            · rcases Nat.lt_or_ge b 51588000 with h55 | h55
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s56 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s57 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s58 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51589500 with h58 | h58
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s59 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s60 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51595000 with h69 | h69
      · rcases Nat.lt_or_ge b 51592500 with h64 | h64
        · rcases Nat.lt_or_ge b 51591500 with h62 | h62
          · rcases Nat.lt_or_ge b 51591000 with h61 | h61
            · rcases Nat.lt_or_ge b 51590500 with h60 | h60
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s61 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s62 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s63 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51592000 with h63 | h63
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s64 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s65 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51594000 with h67 | h67
          · rcases Nat.lt_or_ge b 51593500 with h66 | h66
            · rcases Nat.lt_or_ge b 51593000 with h65 | h65
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s66 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s67 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s68 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51594500 with h68 | h68
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s69 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s70 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51597500 with h74 | h74
        · rcases Nat.lt_or_ge b 51596500 with h72 | h72
          · rcases Nat.lt_or_ge b 51596000 with h71 | h71
            · rcases Nat.lt_or_ge b 51595500 with h70 | h70
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s71 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s72 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s73 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51597000 with h73 | h73
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s74 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s75 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51599000 with h77 | h77
          · rcases Nat.lt_or_ge b 51598500 with h76 | h76
            · rcases Nat.lt_or_ge b 51598000 with h75 | h75
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s76 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s77 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s78 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51599500 with h78 | h78
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s79 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s80 b hb (by omega) (by omega)
