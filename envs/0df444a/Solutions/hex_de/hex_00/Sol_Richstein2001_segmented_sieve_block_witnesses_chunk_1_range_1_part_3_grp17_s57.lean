-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_s57
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-17T17:42:50.227401+00:00
-- url     : https://prove2.me/submissions/8273bf91-c0a7-4ff5-b24b-d2bac0dc7075
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_eb.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1401
import Theorems.hex_dd.hex_5e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1402
import Theorems.hex_79.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1403
import Theorems.hex_36.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1404
import Theorems.hex_a8.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1405
import Theorems.hex_70.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1406
import Theorems.hex_5b.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1407
import Theorems.hex_ac.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1408
import Theorems.hex_9e.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1409
import Theorems.hex_ba.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1410
import Theorems.hex_40.hex_ca.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1411
import Theorems.hex_6c.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1412
import Theorems.hex_88.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1413
import Theorems.hex_63.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1414
import Theorems.hex_af.hex_5d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1415
import Theorems.hex_57.hex_48.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1416
import Theorems.hex_33.hex_e0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1417
import Theorems.hex_b1.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1418
import Theorems.hex_3a.hex_ca.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1419
import Theorems.hex_d8.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1420
import Theorems.hex_84.hex_76.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1421
import Theorems.hex_48.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1422
import Theorems.hex_3d.hex_bf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1423
import Theorems.hex_6e.hex_67.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1424
import Theorems.hex_4b.hex_ad.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1425

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_s57` (blocks [52668000, 52668500)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52668000 <= b) (hhi : b < 52668500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52668260 with h12 | h12
  · rcases Nat.lt_or_ge b 52668140 with h6 | h6
    · rcases Nat.lt_or_ge b 52668080 with h3 | h3
      · rcases Nat.lt_or_ge b 52668040 with h1 | h1
        · rcases Nat.lt_or_ge b 52668020 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1401 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1402 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52668060 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1403 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1404 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52668120 with h5 | h5
        · rcases Nat.lt_or_ge b 52668100 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1405 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1406 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1407 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52668200 with h9 | h9
      · rcases Nat.lt_or_ge b 52668180 with h8 | h8
        · rcases Nat.lt_or_ge b 52668160 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1408 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1409 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1410 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52668240 with h11 | h11
        · rcases Nat.lt_or_ge b 52668220 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1411 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1412 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1413 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52668380 with h18 | h18
    · rcases Nat.lt_or_ge b 52668320 with h15 | h15
      · rcases Nat.lt_or_ge b 52668300 with h14 | h14
        · rcases Nat.lt_or_ge b 52668280 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1414 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1415 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1416 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52668360 with h17 | h17
        · rcases Nat.lt_or_ge b 52668340 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1417 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1418 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1419 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52668440 with h21 | h21
      · rcases Nat.lt_or_ge b 52668420 with h20 | h20
        · rcases Nat.lt_or_ge b 52668400 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1420 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1421 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1422 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52668480 with h23 | h23
        · rcases Nat.lt_or_ge b 52668460 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1423 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1424 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1425 b hb (by omega) (by omega)
