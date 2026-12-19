-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_s25
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-18T23:18:59.974706+00:00
-- url     : https://prove2.me/submissions/8c63ee52-d2b5-48eb-8c25-065cbe5f7851

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_2d.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0601
import Theorems.hex_61.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0602
import Theorems.hex_14.hex_34.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0603
import Theorems.hex_d3.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0604
import Theorems.hex_a3.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0605
import Theorems.hex_3a.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0606
import Theorems.hex_7f.hex_11.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0607
import Theorems.hex_da.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0608
import Theorems.hex_47.hex_02.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0609
import Theorems.hex_d4.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0610
import Theorems.hex_25.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0611
import Theorems.hex_91.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0612
import Theorems.hex_56.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0613
import Theorems.hex_29.hex_f8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0614
import Theorems.hex_fd.hex_ec.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0615
import Theorems.hex_fa.hex_e3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0616
import Theorems.hex_d9.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0617
import Theorems.hex_77.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0618
import Theorems.hex_53.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0619
import Theorems.hex_31.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0620
import Theorems.hex_4b.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0621
import Theorems.hex_85.hex_02.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0622
import Theorems.hex_d9.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0623
import Theorems.hex_ad.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0624
import Theorems.hex_9a.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0625

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_s25` (blocks [53012000, 53012500)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 53012000 <= b) (hhi : b < 53012500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 53012260 with h12 | h12
  · rcases Nat.lt_or_ge b 53012140 with h6 | h6
    · rcases Nat.lt_or_ge b 53012080 with h3 | h3
      · rcases Nat.lt_or_ge b 53012040 with h1 | h1
        · rcases Nat.lt_or_ge b 53012020 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0601 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0602 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 53012060 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0603 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0604 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53012120 with h5 | h5
        · rcases Nat.lt_or_ge b 53012100 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0605 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0606 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0607 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 53012200 with h9 | h9
      · rcases Nat.lt_or_ge b 53012180 with h8 | h8
        · rcases Nat.lt_or_ge b 53012160 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0608 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0609 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0610 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53012240 with h11 | h11
        · rcases Nat.lt_or_ge b 53012220 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0611 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0612 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0613 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 53012380 with h18 | h18
    · rcases Nat.lt_or_ge b 53012320 with h15 | h15
      · rcases Nat.lt_or_ge b 53012300 with h14 | h14
        · rcases Nat.lt_or_ge b 53012280 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0614 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0615 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0616 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53012360 with h17 | h17
        · rcases Nat.lt_or_ge b 53012340 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0617 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0618 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0619 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 53012440 with h21 | h21
      · rcases Nat.lt_or_ge b 53012420 with h20 | h20
        · rcases Nat.lt_or_ge b 53012400 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0620 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0621 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0622 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53012480 with h23 | h23
        · rcases Nat.lt_or_ge b 53012460 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0623 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0624 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0625 b hb (by omega) (by omega)
