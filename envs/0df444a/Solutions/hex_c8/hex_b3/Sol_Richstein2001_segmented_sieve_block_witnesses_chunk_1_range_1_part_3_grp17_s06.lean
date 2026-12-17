-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_s06
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-16T23:39:48.490491+00:00
-- url     : https://prove2.me/submissions/84a53ffb-edd8-4226-b156-a4a8736c46b6

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_2b.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k0126
import Theorems.hex_d0.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k0127
import Theorems.hex_60.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k0128
import Theorems.hex_02.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k0129
import Theorems.hex_13.hex_c9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k0130
import Theorems.hex_06.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k0131
import Theorems.hex_62.hex_23.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k0132
import Theorems.hex_96.hex_b3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k0133
import Theorems.hex_da.hex_60.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k0134
import Theorems.hex_d1.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k0135
import Theorems.hex_3d.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k0136
import Theorems.hex_98.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k0137
import Theorems.hex_68.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k0138
import Theorems.hex_b1.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k0139
import Theorems.hex_35.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k0140
import Theorems.hex_69.hex_9c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k0141
import Theorems.hex_96.hex_6b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k0142
import Theorems.hex_f8.hex_c7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k0143
import Theorems.hex_1c.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k0144
import Theorems.hex_2c.hex_6a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k0145
import Theorems.hex_79.hex_65.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k0146
import Theorems.hex_d3.hex_03.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k0147
import Theorems.hex_ca.hex_7c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k0148
import Theorems.hex_46.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k0149
import Theorems.hex_86.hex_76.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k0150

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_s06` (blocks [52642500, 52643000)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52642500 <= b) (hhi : b < 52643000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52642760 with h12 | h12
  · rcases Nat.lt_or_ge b 52642640 with h6 | h6
    · rcases Nat.lt_or_ge b 52642580 with h3 | h3
      · rcases Nat.lt_or_ge b 52642540 with h1 | h1
        · rcases Nat.lt_or_ge b 52642520 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k0126 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k0127 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52642560 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k0128 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k0129 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52642620 with h5 | h5
        · rcases Nat.lt_or_ge b 52642600 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k0130 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k0131 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k0132 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52642700 with h9 | h9
      · rcases Nat.lt_or_ge b 52642680 with h8 | h8
        · rcases Nat.lt_or_ge b 52642660 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k0133 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k0134 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k0135 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52642740 with h11 | h11
        · rcases Nat.lt_or_ge b 52642720 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k0136 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k0137 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k0138 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52642880 with h18 | h18
    · rcases Nat.lt_or_ge b 52642820 with h15 | h15
      · rcases Nat.lt_or_ge b 52642800 with h14 | h14
        · rcases Nat.lt_or_ge b 52642780 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k0139 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k0140 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k0141 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52642860 with h17 | h17
        · rcases Nat.lt_or_ge b 52642840 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k0142 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k0143 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k0144 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52642940 with h21 | h21
      · rcases Nat.lt_or_ge b 52642920 with h20 | h20
        · rcases Nat.lt_or_ge b 52642900 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k0145 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k0146 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k0147 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52642980 with h23 | h23
        · rcases Nat.lt_or_ge b 52642960 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k0148 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k0149 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k0150 b hb (by omega) (by omega)
