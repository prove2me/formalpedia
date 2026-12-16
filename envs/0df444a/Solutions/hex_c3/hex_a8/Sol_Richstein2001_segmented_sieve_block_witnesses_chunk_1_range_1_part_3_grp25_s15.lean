-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_s15
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-16T01:53:58.584483+00:00
-- url     : https://prove2.me/submissions/4a77e49f-9956-4a9f-a735-e3cc8ba051db

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_61.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0351
import Theorems.hex_74.hex_a6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0352
import Theorems.hex_92.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0353
import Theorems.hex_40.hex_0e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0354
import Theorems.hex_c3.hex_a3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0355
import Theorems.hex_2f.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0356
import Theorems.hex_1c.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0357
import Theorems.hex_77.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0358
import Theorems.hex_8b.hex_22.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0359
import Theorems.hex_cf.hex_41.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0360
import Theorems.hex_50.hex_91.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0361
import Theorems.hex_26.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0362
import Theorems.hex_34.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0363
import Theorems.hex_60.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0364
import Theorems.hex_0c.hex_5b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0365
import Theorems.hex_fb.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0366
import Theorems.hex_9b.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0367
import Theorems.hex_6d.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0368
import Theorems.hex_0c.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0369
import Theorems.hex_a0.hex_11.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0370
import Theorems.hex_48.hex_33.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0371
import Theorems.hex_43.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0372
import Theorems.hex_13.hex_e7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0373
import Theorems.hex_41.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0374
import Theorems.hex_78.hex_4c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0375

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_s15` (blocks [52967000, 52967500)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52967000 <= b) (hhi : b < 52967500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52967260 with h12 | h12
  · rcases Nat.lt_or_ge b 52967140 with h6 | h6
    · rcases Nat.lt_or_ge b 52967080 with h3 | h3
      · rcases Nat.lt_or_ge b 52967040 with h1 | h1
        · rcases Nat.lt_or_ge b 52967020 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0351 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0352 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52967060 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0353 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0354 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52967120 with h5 | h5
        · rcases Nat.lt_or_ge b 52967100 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0355 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0356 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0357 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52967200 with h9 | h9
      · rcases Nat.lt_or_ge b 52967180 with h8 | h8
        · rcases Nat.lt_or_ge b 52967160 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0358 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0359 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0360 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52967240 with h11 | h11
        · rcases Nat.lt_or_ge b 52967220 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0361 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0362 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0363 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52967380 with h18 | h18
    · rcases Nat.lt_or_ge b 52967320 with h15 | h15
      · rcases Nat.lt_or_ge b 52967300 with h14 | h14
        · rcases Nat.lt_or_ge b 52967280 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0364 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0365 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0366 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52967360 with h17 | h17
        · rcases Nat.lt_or_ge b 52967340 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0367 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0368 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0369 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52967440 with h21 | h21
      · rcases Nat.lt_or_ge b 52967420 with h20 | h20
        · rcases Nat.lt_or_ge b 52967400 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0370 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0371 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0372 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52967480 with h23 | h23
        · rcases Nat.lt_or_ge b 52967460 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0373 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0374 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0375 b hb (by omega) (by omega)
