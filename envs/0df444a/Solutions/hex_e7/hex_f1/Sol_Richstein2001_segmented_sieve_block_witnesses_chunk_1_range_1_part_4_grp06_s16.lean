-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_s16
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-19T07:42:32.575288+00:00
-- url     : https://prove2.me/submissions/cf786c6f-b57b-4210-b400-a84d78a60dda

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_0e.hex_a3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0376
import Theorems.hex_f3.hex_b3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0377
import Theorems.hex_b7.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0378
import Theorems.hex_e3.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0379
import Theorems.hex_47.hex_f3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0380
import Theorems.hex_93.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0381
import Theorems.hex_2e.hex_e2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0382
import Theorems.hex_46.hex_9d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0383
import Theorems.hex_44.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0384
import Theorems.hex_80.hex_03.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0385
import Theorems.hex_6b.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0386
import Theorems.hex_78.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0387
import Theorems.hex_e7.hex_1b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0388
import Theorems.hex_05.hex_50.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0389
import Theorems.hex_9a.hex_f6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0390
import Theorems.hex_b5.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0391
import Theorems.hex_31.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0392
import Theorems.hex_47.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0393
import Theorems.hex_56.hex_bb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0394
import Theorems.hex_35.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0395
import Theorems.hex_80.hex_e6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0396
import Theorems.hex_1c.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0397
import Theorems.hex_62.hex_b0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0398
import Theorems.hex_2f.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0399
import Theorems.hex_e3.hex_f1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0400

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_s16` (blocks [53207500, 53208000)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 53207500 <= b) (hhi : b < 53208000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 53207760 with h12 | h12
  · rcases Nat.lt_or_ge b 53207640 with h6 | h6
    · rcases Nat.lt_or_ge b 53207580 with h3 | h3
      · rcases Nat.lt_or_ge b 53207540 with h1 | h1
        · rcases Nat.lt_or_ge b 53207520 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0376 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0377 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 53207560 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0378 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0379 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53207620 with h5 | h5
        · rcases Nat.lt_or_ge b 53207600 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0380 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0381 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0382 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 53207700 with h9 | h9
      · rcases Nat.lt_or_ge b 53207680 with h8 | h8
        · rcases Nat.lt_or_ge b 53207660 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0383 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0384 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0385 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53207740 with h11 | h11
        · rcases Nat.lt_or_ge b 53207720 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0386 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0387 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0388 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 53207880 with h18 | h18
    · rcases Nat.lt_or_ge b 53207820 with h15 | h15
      · rcases Nat.lt_or_ge b 53207800 with h14 | h14
        · rcases Nat.lt_or_ge b 53207780 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0389 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0390 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0391 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53207860 with h17 | h17
        · rcases Nat.lt_or_ge b 53207840 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0392 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0393 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0394 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 53207940 with h21 | h21
      · rcases Nat.lt_or_ge b 53207920 with h20 | h20
        · rcases Nat.lt_or_ge b 53207900 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0395 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0396 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0397 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53207980 with h23 | h23
        · rcases Nat.lt_or_ge b 53207960 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0398 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0399 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0400 b hb (by omega) (by omega)
