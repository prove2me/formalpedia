-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-18T11:05:52.791821+00:00
-- url     : https://prove2.me/submissions/5cf1766a-bf62-4a25-9bc5-e21d2af2c178

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_b1.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s01
import Theorems.hex_60.hex_7c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s02
import Theorems.hex_d5.hex_5d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s03
import Theorems.hex_84.hex_c0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s04
import Theorems.hex_f4.hex_42.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s05
import Theorems.hex_9e.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s06
import Theorems.hex_e1.hex_e3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s07
import Theorems.hex_05.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s08
import Theorems.hex_e6.hex_95.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s09
import Theorems.hex_fb.hex_3f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s10
import Theorems.hex_e4.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s11
import Theorems.hex_ef.hex_21.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s12
import Theorems.hex_ce.hex_29.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s13
import Theorems.hex_9f.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s14
import Theorems.hex_0c.hex_ad.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s15
import Theorems.hex_61.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s16
import Theorems.hex_11.hex_ff.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s17
import Theorems.hex_fa.hex_08.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s18
import Theorems.hex_20.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s19
import Theorems.hex_65.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s20
import Theorems.hex_64.hex_5f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s21
import Theorems.hex_9d.hex_ff.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s22
import Theorems.hex_b8.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s23
import Theorems.hex_f2.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s24
import Theorems.hex_d1.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s25
import Theorems.hex_ed.hex_a6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s26
import Theorems.hex_03.hex_67.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s27
import Theorems.hex_62.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s28
import Theorems.hex_40.hex_09.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s29
import Theorems.hex_06.hex_50.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s30
import Theorems.hex_20.hex_e6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s31
import Theorems.hex_80.hex_39.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s32
import Theorems.hex_07.hex_fc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s33
import Theorems.hex_ea.hex_94.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s34
import Theorems.hex_24.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s35
import Theorems.hex_a3.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s36
import Theorems.hex_73.hex_ab.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s37
import Theorems.hex_9b.hex_fb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s38
import Theorems.hex_5e.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s39
import Theorems.hex_c8.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s40
import Theorems.hex_99.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s41
import Theorems.hex_79.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s42
import Theorems.hex_b5.hex_67.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s43
import Theorems.hex_cc.hex_88.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s44
import Theorems.hex_72.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s45
import Theorems.hex_c2.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s46
import Theorems.hex_ae.hex_26.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s47
import Theorems.hex_67.hex_52.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s48
import Theorems.hex_e7.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s49
import Theorems.hex_5b.hex_5f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s50
import Theorems.hex_fd.hex_d0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s51
import Theorems.hex_cd.hex_9c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s52
import Theorems.hex_90.hex_80.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s53
import Theorems.hex_2e.hex_17.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s54
import Theorems.hex_15.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s55
import Theorems.hex_86.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s56
import Theorems.hex_c1.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s57
import Theorems.hex_41.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s58
import Theorems.hex_76.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s59
import Theorems.hex_8a.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s60
import Theorems.hex_18.hex_fa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s61
import Theorems.hex_77.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s62
import Theorems.hex_bd.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s63
import Theorems.hex_e3.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s64
import Theorems.hex_20.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s65
import Theorems.hex_e7.hex_22.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s66
import Theorems.hex_3a.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s67
import Theorems.hex_13.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s68
import Theorems.hex_c0.hex_f4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s69
import Theorems.hex_d6.hex_ca.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s70
import Theorems.hex_19.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s71
import Theorems.hex_88.hex_67.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s72
import Theorems.hex_fd.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s73
import Theorems.hex_4a.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s74
import Theorems.hex_a4.hex_da.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s75
import Theorems.hex_a2.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s76
import Theorems.hex_fe.hex_00.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s77
import Theorems.hex_e6.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s78
import Theorems.hex_35.hex_6d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s79
import Theorems.hex_28.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s80

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10` (blocks [52360000, 52400000)) to 80 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52360000 <= b) (hhi : b < 52400000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52380000 with h39 | h39
  · rcases Nat.lt_or_ge b 52370000 with h19 | h19
    · rcases Nat.lt_or_ge b 52365000 with h9 | h9
      · rcases Nat.lt_or_ge b 52362500 with h4 | h4
        · rcases Nat.lt_or_ge b 52361500 with h2 | h2
          · rcases Nat.lt_or_ge b 52361000 with h1 | h1
            · rcases Nat.lt_or_ge b 52360500 with h0 | h0
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s01 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s02 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s03 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52362000 with h3 | h3
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s04 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s05 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52364000 with h7 | h7
          · rcases Nat.lt_or_ge b 52363500 with h6 | h6
            · rcases Nat.lt_or_ge b 52363000 with h5 | h5
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s06 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s07 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s08 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52364500 with h8 | h8
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s09 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s10 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52367500 with h14 | h14
        · rcases Nat.lt_or_ge b 52366500 with h12 | h12
          · rcases Nat.lt_or_ge b 52366000 with h11 | h11
            · rcases Nat.lt_or_ge b 52365500 with h10 | h10
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s11 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s12 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s13 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52367000 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s14 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s15 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52369000 with h17 | h17
          · rcases Nat.lt_or_ge b 52368500 with h16 | h16
            · rcases Nat.lt_or_ge b 52368000 with h15 | h15
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s16 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s17 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s18 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52369500 with h18 | h18
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s19 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s20 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52375000 with h29 | h29
      · rcases Nat.lt_or_ge b 52372500 with h24 | h24
        · rcases Nat.lt_or_ge b 52371500 with h22 | h22
          · rcases Nat.lt_or_ge b 52371000 with h21 | h21
            · rcases Nat.lt_or_ge b 52370500 with h20 | h20
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s21 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s22 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s23 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52372000 with h23 | h23
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s24 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s25 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52374000 with h27 | h27
          · rcases Nat.lt_or_ge b 52373500 with h26 | h26
            · rcases Nat.lt_or_ge b 52373000 with h25 | h25
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s26 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s27 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s28 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52374500 with h28 | h28
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s29 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s30 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52377500 with h34 | h34
        · rcases Nat.lt_or_ge b 52376500 with h32 | h32
          · rcases Nat.lt_or_ge b 52376000 with h31 | h31
            · rcases Nat.lt_or_ge b 52375500 with h30 | h30
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s31 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s32 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s33 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52377000 with h33 | h33
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s34 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s35 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52379000 with h37 | h37
          · rcases Nat.lt_or_ge b 52378500 with h36 | h36
            · rcases Nat.lt_or_ge b 52378000 with h35 | h35
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s36 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s37 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s38 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52379500 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s39 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s40 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52390000 with h59 | h59
    · rcases Nat.lt_or_ge b 52385000 with h49 | h49
      · rcases Nat.lt_or_ge b 52382500 with h44 | h44
        · rcases Nat.lt_or_ge b 52381500 with h42 | h42
          · rcases Nat.lt_or_ge b 52381000 with h41 | h41
            · rcases Nat.lt_or_ge b 52380500 with h40 | h40
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s41 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s42 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s43 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52382000 with h43 | h43
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s44 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s45 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52384000 with h47 | h47
          · rcases Nat.lt_or_ge b 52383500 with h46 | h46
            · rcases Nat.lt_or_ge b 52383000 with h45 | h45
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s46 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s47 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s48 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52384500 with h48 | h48
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s49 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s50 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52387500 with h54 | h54
        · rcases Nat.lt_or_ge b 52386500 with h52 | h52
          · rcases Nat.lt_or_ge b 52386000 with h51 | h51
            · rcases Nat.lt_or_ge b 52385500 with h50 | h50
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s51 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s52 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s53 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52387000 with h53 | h53
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s54 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s55 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52389000 with h57 | h57
          · rcases Nat.lt_or_ge b 52388500 with h56 | h56
            · rcases Nat.lt_or_ge b 52388000 with h55 | h55
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s56 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s57 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s58 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52389500 with h58 | h58
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s59 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s60 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52395000 with h69 | h69
      · rcases Nat.lt_or_ge b 52392500 with h64 | h64
        · rcases Nat.lt_or_ge b 52391500 with h62 | h62
          · rcases Nat.lt_or_ge b 52391000 with h61 | h61
            · rcases Nat.lt_or_ge b 52390500 with h60 | h60
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s61 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s62 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s63 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52392000 with h63 | h63
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s64 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s65 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52394000 with h67 | h67
          · rcases Nat.lt_or_ge b 52393500 with h66 | h66
            · rcases Nat.lt_or_ge b 52393000 with h65 | h65
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s66 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s67 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s68 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52394500 with h68 | h68
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s69 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s70 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52397500 with h74 | h74
        · rcases Nat.lt_or_ge b 52396500 with h72 | h72
          · rcases Nat.lt_or_ge b 52396000 with h71 | h71
            · rcases Nat.lt_or_ge b 52395500 with h70 | h70
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s71 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s72 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s73 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52397000 with h73 | h73
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s74 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s75 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52399000 with h77 | h77
          · rcases Nat.lt_or_ge b 52398500 with h76 | h76
            · rcases Nat.lt_or_ge b 52398000 with h75 | h75
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s76 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s77 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s78 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52399500 with h78 | h78
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s79 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s80 b hb (by omega) (by omega)
