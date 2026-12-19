-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_s06
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-19T07:11:20.602379+00:00
-- url     : https://prove2.me/submissions/af414982-367f-4775-9bb6-59a445a2e3d7

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_a3.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0126
import Theorems.hex_03.hex_18.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0127
import Theorems.hex_3c.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0128
import Theorems.hex_a4.hex_60.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0129
import Theorems.hex_1b.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0130
import Theorems.hex_66.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0131
import Theorems.hex_72.hex_5e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0132
import Theorems.hex_e4.hex_11.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0133
import Theorems.hex_11.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0134
import Theorems.hex_c5.hex_0b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0135
import Theorems.hex_29.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0136
import Theorems.hex_c2.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0137
import Theorems.hex_3a.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0138
import Theorems.hex_61.hex_1b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0139
import Theorems.hex_7d.hex_58.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0140
import Theorems.hex_ef.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0141
import Theorems.hex_3e.hex_5a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0142
import Theorems.hex_45.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0143
import Theorems.hex_f9.hex_50.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0144
import Theorems.hex_3f.hex_3d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0145
import Theorems.hex_36.hex_cd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0146
import Theorems.hex_f7.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0147
import Theorems.hex_36.hex_ff.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0148
import Theorems.hex_00.hex_9d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0149
import Theorems.hex_12.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0150

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_s06` (blocks [53202500, 53203000)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 53202500 <= b) (hhi : b < 53203000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 53202760 with h12 | h12
  · rcases Nat.lt_or_ge b 53202640 with h6 | h6
    · rcases Nat.lt_or_ge b 53202580 with h3 | h3
      · rcases Nat.lt_or_ge b 53202540 with h1 | h1
        · rcases Nat.lt_or_ge b 53202520 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0126 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0127 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 53202560 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0128 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0129 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53202620 with h5 | h5
        · rcases Nat.lt_or_ge b 53202600 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0130 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0131 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0132 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 53202700 with h9 | h9
      · rcases Nat.lt_or_ge b 53202680 with h8 | h8
        · rcases Nat.lt_or_ge b 53202660 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0133 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0134 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0135 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53202740 with h11 | h11
        · rcases Nat.lt_or_ge b 53202720 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0136 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0137 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0138 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 53202880 with h18 | h18
    · rcases Nat.lt_or_ge b 53202820 with h15 | h15
      · rcases Nat.lt_or_ge b 53202800 with h14 | h14
        · rcases Nat.lt_or_ge b 53202780 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0139 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0140 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0141 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53202860 with h17 | h17
        · rcases Nat.lt_or_ge b 53202840 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0142 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0143 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0144 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 53202940 with h21 | h21
      · rcases Nat.lt_or_ge b 53202920 with h20 | h20
        · rcases Nat.lt_or_ge b 53202900 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0145 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0146 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0147 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53202980 with h23 | h23
        · rcases Nat.lt_or_ge b 53202960 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0148 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0149 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0150 b hb (by omega) (by omega)
