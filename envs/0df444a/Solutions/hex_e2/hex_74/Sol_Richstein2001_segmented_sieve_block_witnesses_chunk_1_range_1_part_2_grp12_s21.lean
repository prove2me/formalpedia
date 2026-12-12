-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s21
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-12T21:17:33.532651+00:00
-- url     : https://prove2.me/submissions/c062291a-17a2-43db-958f-2a846f08b1ef

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_dd.hex_52.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1001
import Theorems.hex_17.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1002
import Theorems.hex_ce.hex_21.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1003
import Theorems.hex_a9.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1004
import Theorems.hex_f2.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1005
import Theorems.hex_b5.hex_f8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1006
import Theorems.hex_5e.hex_da.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1007
import Theorems.hex_c5.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1008
import Theorems.hex_7a.hex_42.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1009
import Theorems.hex_0b.hex_88.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1010
import Theorems.hex_71.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1011
import Theorems.hex_6c.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1012
import Theorems.hex_b5.hex_f7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1013
import Theorems.hex_81.hex_90.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1014
import Theorems.hex_ce.hex_50.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1015
import Theorems.hex_42.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1016
import Theorems.hex_14.hex_bd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1017
import Theorems.hex_f8.hex_08.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1018
import Theorems.hex_a6.hex_c5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1019
import Theorems.hex_1d.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1020
import Theorems.hex_07.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1021
import Theorems.hex_c2.hex_34.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1022
import Theorems.hex_9f.hex_e2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1023
import Theorems.hex_3a.hex_46.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1024
import Theorems.hex_fb.hex_39.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1025
import Theorems.hex_50.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1026
import Theorems.hex_55.hex_02.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1027
import Theorems.hex_21.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1028
import Theorems.hex_cb.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1029
import Theorems.hex_d3.hex_e7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1030
import Theorems.hex_45.hex_fc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1031
import Theorems.hex_08.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1032
import Theorems.hex_dc.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1033
import Theorems.hex_fa.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1034
import Theorems.hex_56.hex_88.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1035
import Theorems.hex_c5.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1036
import Theorems.hex_5a.hex_30.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1037
import Theorems.hex_7c.hex_f8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1038
import Theorems.hex_5e.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1039
import Theorems.hex_41.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1040
import Theorems.hex_49.hex_fc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1041
import Theorems.hex_28.hex_f6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1042
import Theorems.hex_7d.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1043
import Theorems.hex_61.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1044
import Theorems.hex_c4.hex_c9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1045
import Theorems.hex_21.hex_22.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1046
import Theorems.hex_7d.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1047
import Theorems.hex_d9.hex_fc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1048
import Theorems.hex_29.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1049
import Theorems.hex_69.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1050

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s21` (blocks [51450000, 51450500)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51450000 <= b) (hhi : b < 51450500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 51450250 with h24 | h24
  · rcases Nat.lt_or_ge b 51450130 with h12 | h12
    · rcases Nat.lt_or_ge b 51450070 with h6 | h6
      · rcases Nat.lt_or_ge b 51450040 with h3 | h3
        · rcases Nat.lt_or_ge b 51450020 with h1 | h1
          · rcases Nat.lt_or_ge b 51450010 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1001 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1002 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51450030 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1003 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1004 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51450060 with h5 | h5
          · rcases Nat.lt_or_ge b 51450050 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1005 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1006 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1007 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51450100 with h9 | h9
        · rcases Nat.lt_or_ge b 51450090 with h8 | h8
          · rcases Nat.lt_or_ge b 51450080 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1008 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1009 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1010 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51450120 with h11 | h11
          · rcases Nat.lt_or_ge b 51450110 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1011 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1012 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1013 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51450190 with h18 | h18
      · rcases Nat.lt_or_ge b 51450160 with h15 | h15
        · rcases Nat.lt_or_ge b 51450150 with h14 | h14
          · rcases Nat.lt_or_ge b 51450140 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1014 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1015 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1016 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51450180 with h17 | h17
          · rcases Nat.lt_or_ge b 51450170 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1017 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1018 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1019 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51450220 with h21 | h21
        · rcases Nat.lt_or_ge b 51450210 with h20 | h20
          · rcases Nat.lt_or_ge b 51450200 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1020 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1021 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1022 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51450240 with h23 | h23
          · rcases Nat.lt_or_ge b 51450230 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1023 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1024 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1025 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 51450380 with h37 | h37
    · rcases Nat.lt_or_ge b 51450320 with h31 | h31
      · rcases Nat.lt_or_ge b 51450290 with h28 | h28
        · rcases Nat.lt_or_ge b 51450270 with h26 | h26
          · rcases Nat.lt_or_ge b 51450260 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1026 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1027 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51450280 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1028 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1029 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51450310 with h30 | h30
          · rcases Nat.lt_or_ge b 51450300 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1030 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1031 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1032 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51450350 with h34 | h34
        · rcases Nat.lt_or_ge b 51450340 with h33 | h33
          · rcases Nat.lt_or_ge b 51450330 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1033 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1034 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1035 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51450370 with h36 | h36
          · rcases Nat.lt_or_ge b 51450360 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1036 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1037 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1038 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51450440 with h43 | h43
      · rcases Nat.lt_or_ge b 51450410 with h40 | h40
        · rcases Nat.lt_or_ge b 51450400 with h39 | h39
          · rcases Nat.lt_or_ge b 51450390 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1039 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1040 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1041 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51450430 with h42 | h42
          · rcases Nat.lt_or_ge b 51450420 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1042 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1043 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1044 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51450470 with h46 | h46
        · rcases Nat.lt_or_ge b 51450460 with h45 | h45
          · rcases Nat.lt_or_ge b 51450450 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1045 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1046 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1047 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51450490 with h48 | h48
          · rcases Nat.lt_or_ge b 51450480 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1048 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1049 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1050 b hb (by omega) (by omega)
