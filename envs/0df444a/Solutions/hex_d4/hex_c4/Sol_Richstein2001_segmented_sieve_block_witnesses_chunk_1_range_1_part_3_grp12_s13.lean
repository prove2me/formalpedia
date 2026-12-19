-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_s13
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-18T14:26:04.635568+00:00
-- url     : https://prove2.me/submissions/4a81b68d-89ac-47d0-af22-601632f760db

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_fd.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0301
import Theorems.hex_a2.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0302
import Theorems.hex_be.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0303
import Theorems.hex_a4.hex_d0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0304
import Theorems.hex_60.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0305
import Theorems.hex_a7.hex_8e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0306
import Theorems.hex_23.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0307
import Theorems.hex_c9.hex_17.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0308
import Theorems.hex_83.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0309
import Theorems.hex_5f.hex_c2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0310
import Theorems.hex_fc.hex_92.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0311
import Theorems.hex_a7.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0312
import Theorems.hex_dd.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0313
import Theorems.hex_95.hex_f8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0314
import Theorems.hex_67.hex_e1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0315
import Theorems.hex_4a.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0316
import Theorems.hex_db.hex_3f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0317
import Theorems.hex_47.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0318
import Theorems.hex_7a.hex_09.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0319
import Theorems.hex_fd.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0320
import Theorems.hex_b0.hex_5b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0321
import Theorems.hex_02.hex_18.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0322
import Theorems.hex_a4.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0323
import Theorems.hex_f9.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0324
import Theorems.hex_1c.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0325

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_s13` (blocks [52446000, 52446500)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52446000 <= b) (hhi : b < 52446500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52446260 with h12 | h12
  · rcases Nat.lt_or_ge b 52446140 with h6 | h6
    · rcases Nat.lt_or_ge b 52446080 with h3 | h3
      · rcases Nat.lt_or_ge b 52446040 with h1 | h1
        · rcases Nat.lt_or_ge b 52446020 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0301 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0302 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52446060 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0303 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0304 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52446120 with h5 | h5
        · rcases Nat.lt_or_ge b 52446100 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0305 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0306 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0307 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52446200 with h9 | h9
      · rcases Nat.lt_or_ge b 52446180 with h8 | h8
        · rcases Nat.lt_or_ge b 52446160 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0308 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0309 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0310 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52446240 with h11 | h11
        · rcases Nat.lt_or_ge b 52446220 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0311 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0312 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0313 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52446380 with h18 | h18
    · rcases Nat.lt_or_ge b 52446320 with h15 | h15
      · rcases Nat.lt_or_ge b 52446300 with h14 | h14
        · rcases Nat.lt_or_ge b 52446280 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0314 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0315 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0316 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52446360 with h17 | h17
        · rcases Nat.lt_or_ge b 52446340 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0317 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0318 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0319 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52446440 with h21 | h21
      · rcases Nat.lt_or_ge b 52446420 with h20 | h20
        · rcases Nat.lt_or_ge b 52446400 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0320 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0321 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0322 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52446480 with h23 | h23
        · rcases Nat.lt_or_ge b 52446460 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0323 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0324 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0325 b hb (by omega) (by omega)
