-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_s10
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-16T17:09:25.147628+00:00
-- url     : https://prove2.me/submissions/6bc106c9-8a0e-4a92-b36b-bf7c3b6c3313

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_3e.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0226
import Theorems.hex_f5.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0227
import Theorems.hex_29.hex_5a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0228
import Theorems.hex_01.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0229
import Theorems.hex_1c.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0230
import Theorems.hex_7d.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0231
import Theorems.hex_e6.hex_5d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0232
import Theorems.hex_65.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0233
import Theorems.hex_d4.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0234
import Theorems.hex_e1.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0235
import Theorems.hex_21.hex_ab.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0236
import Theorems.hex_a1.hex_27.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0237
import Theorems.hex_a7.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0238
import Theorems.hex_1e.hex_f4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0239
import Theorems.hex_c6.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0240
import Theorems.hex_de.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0241
import Theorems.hex_81.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0242
import Theorems.hex_77.hex_30.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0243
import Theorems.hex_0c.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0244
import Theorems.hex_ec.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0245
import Theorems.hex_d1.hex_e3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0246
import Theorems.hex_b0.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0247
import Theorems.hex_a6.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0248
import Theorems.hex_8c.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0249
import Theorems.hex_3f.hex_3d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0250

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_s10` (blocks [52684500, 52685000)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52684500 <= b) (hhi : b < 52685000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52684760 with h12 | h12
  · rcases Nat.lt_or_ge b 52684640 with h6 | h6
    · rcases Nat.lt_or_ge b 52684580 with h3 | h3
      · rcases Nat.lt_or_ge b 52684540 with h1 | h1
        · rcases Nat.lt_or_ge b 52684520 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0226 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0227 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52684560 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0228 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0229 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52684620 with h5 | h5
        · rcases Nat.lt_or_ge b 52684600 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0230 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0231 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0232 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52684700 with h9 | h9
      · rcases Nat.lt_or_ge b 52684680 with h8 | h8
        · rcases Nat.lt_or_ge b 52684660 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0233 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0234 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0235 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52684740 with h11 | h11
        · rcases Nat.lt_or_ge b 52684720 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0236 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0237 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0238 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52684880 with h18 | h18
    · rcases Nat.lt_or_ge b 52684820 with h15 | h15
      · rcases Nat.lt_or_ge b 52684800 with h14 | h14
        · rcases Nat.lt_or_ge b 52684780 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0239 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0240 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0241 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52684860 with h17 | h17
        · rcases Nat.lt_or_ge b 52684840 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0242 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0243 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0244 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52684940 with h21 | h21
      · rcases Nat.lt_or_ge b 52684920 with h20 | h20
        · rcases Nat.lt_or_ge b 52684900 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0245 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0246 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0247 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52684980 with h23 | h23
        · rcases Nat.lt_or_ge b 52684960 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0248 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0249 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k0250 b hb (by omega) (by omega)
