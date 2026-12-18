-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_s11
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-17T22:03:47.507787+00:00
-- url     : https://prove2.me/submissions/1e57922d-3484-4dc6-80b0-a5df76205cf8

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_e6.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0251
import Theorems.hex_64.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0252
import Theorems.hex_84.hex_6a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0253
import Theorems.hex_f5.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0254
import Theorems.hex_85.hex_65.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0255
import Theorems.hex_f0.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0256
import Theorems.hex_59.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0257
import Theorems.hex_92.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0258
import Theorems.hex_e6.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0259
import Theorems.hex_15.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0260
import Theorems.hex_af.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0261
import Theorems.hex_20.hex_f4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0262
import Theorems.hex_87.hex_2b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0263
import Theorems.hex_37.hex_92.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0264
import Theorems.hex_0b.hex_c3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0265
import Theorems.hex_ac.hex_70.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0266
import Theorems.hex_30.hex_d0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0267
import Theorems.hex_50.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0268
import Theorems.hex_ce.hex_23.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0269
import Theorems.hex_91.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0270
import Theorems.hex_f2.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0271
import Theorems.hex_89.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0272
import Theorems.hex_58.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0273
import Theorems.hex_d4.hex_b3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0274
import Theorems.hex_27.hex_f1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0275

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_s11` (blocks [52565000, 52565500)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52565000 <= b) (hhi : b < 52565500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52565260 with h12 | h12
  · rcases Nat.lt_or_ge b 52565140 with h6 | h6
    · rcases Nat.lt_or_ge b 52565080 with h3 | h3
      · rcases Nat.lt_or_ge b 52565040 with h1 | h1
        · rcases Nat.lt_or_ge b 52565020 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0251 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0252 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52565060 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0253 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0254 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52565120 with h5 | h5
        · rcases Nat.lt_or_ge b 52565100 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0255 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0256 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0257 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52565200 with h9 | h9
      · rcases Nat.lt_or_ge b 52565180 with h8 | h8
        · rcases Nat.lt_or_ge b 52565160 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0258 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0259 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0260 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52565240 with h11 | h11
        · rcases Nat.lt_or_ge b 52565220 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0261 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0262 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0263 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52565380 with h18 | h18
    · rcases Nat.lt_or_ge b 52565320 with h15 | h15
      · rcases Nat.lt_or_ge b 52565300 with h14 | h14
        · rcases Nat.lt_or_ge b 52565280 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0264 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0265 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0266 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52565360 with h17 | h17
        · rcases Nat.lt_or_ge b 52565340 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0267 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0268 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0269 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52565440 with h21 | h21
      · rcases Nat.lt_or_ge b 52565420 with h20 | h20
        · rcases Nat.lt_or_ge b 52565400 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0270 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0271 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0272 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52565480 with h23 | h23
        · rcases Nat.lt_or_ge b 52565460 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0273 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0274 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0275 b hb (by omega) (by omega)
