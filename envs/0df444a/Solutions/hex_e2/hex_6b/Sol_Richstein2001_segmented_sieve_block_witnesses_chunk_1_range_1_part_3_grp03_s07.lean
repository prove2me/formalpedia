-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_s07
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-17T05:27:34.641484+00:00
-- url     : https://prove2.me/submissions/f3dc6d9f-8337-4154-b492-164924a82c58

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_41.hex_27.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0151
import Theorems.hex_1a.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0152
import Theorems.hex_1d.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0153
import Theorems.hex_39.hex_65.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0154
import Theorems.hex_e2.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0155
import Theorems.hex_cd.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0156
import Theorems.hex_95.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0157
import Theorems.hex_bb.hex_d6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0158
import Theorems.hex_28.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0159
import Theorems.hex_60.hex_0e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0160
import Theorems.hex_e5.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0161
import Theorems.hex_0c.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0162
import Theorems.hex_69.hex_70.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0163
import Theorems.hex_c6.hex_90.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0164
import Theorems.hex_17.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0165
import Theorems.hex_21.hex_e2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0166
import Theorems.hex_89.hex_56.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0167
import Theorems.hex_ab.hex_b0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0168
import Theorems.hex_1b.hex_c4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0169
import Theorems.hex_fe.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0170
import Theorems.hex_e3.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0171
import Theorems.hex_1c.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0172
import Theorems.hex_09.hex_18.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0173
import Theorems.hex_23.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0174
import Theorems.hex_bc.hex_99.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0175

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_s07` (blocks [52083000, 52083500)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52083000 <= b) (hhi : b < 52083500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52083260 with h12 | h12
  · rcases Nat.lt_or_ge b 52083140 with h6 | h6
    · rcases Nat.lt_or_ge b 52083080 with h3 | h3
      · rcases Nat.lt_or_ge b 52083040 with h1 | h1
        · rcases Nat.lt_or_ge b 52083020 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0151 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0152 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52083060 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0153 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0154 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52083120 with h5 | h5
        · rcases Nat.lt_or_ge b 52083100 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0155 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0156 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0157 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52083200 with h9 | h9
      · rcases Nat.lt_or_ge b 52083180 with h8 | h8
        · rcases Nat.lt_or_ge b 52083160 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0158 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0159 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0160 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52083240 with h11 | h11
        · rcases Nat.lt_or_ge b 52083220 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0161 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0162 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0163 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52083380 with h18 | h18
    · rcases Nat.lt_or_ge b 52083320 with h15 | h15
      · rcases Nat.lt_or_ge b 52083300 with h14 | h14
        · rcases Nat.lt_or_ge b 52083280 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0164 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0165 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0166 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52083360 with h17 | h17
        · rcases Nat.lt_or_ge b 52083340 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0167 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0168 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0169 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52083440 with h21 | h21
      · rcases Nat.lt_or_ge b 52083420 with h20 | h20
        · rcases Nat.lt_or_ge b 52083400 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0170 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0171 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0172 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52083480 with h23 | h23
        · rcases Nat.lt_or_ge b 52083460 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0173 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0174 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0175 b hb (by omega) (by omega)
