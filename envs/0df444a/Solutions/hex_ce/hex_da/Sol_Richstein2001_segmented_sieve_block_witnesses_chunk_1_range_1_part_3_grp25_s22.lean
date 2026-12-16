-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_s22
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-16T01:58:48.644634+00:00
-- url     : https://prove2.me/submissions/4c039ec5-8521-4a4b-a4f0-257d9b53695c

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_80.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0526
import Theorems.hex_2d.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0527
import Theorems.hex_59.hex_c9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0528
import Theorems.hex_f2.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0529
import Theorems.hex_f3.hex_4c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0530
import Theorems.hex_70.hex_e2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0531
import Theorems.hex_36.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0532
import Theorems.hex_69.hex_fc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0533
import Theorems.hex_9e.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0534
import Theorems.hex_3f.hex_1b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0535
import Theorems.hex_4e.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0536
import Theorems.hex_9d.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0537
import Theorems.hex_f0.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0538
import Theorems.hex_41.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0539
import Theorems.hex_00.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0540
import Theorems.hex_93.hex_9d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0541
import Theorems.hex_ca.hex_33.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0542
import Theorems.hex_dc.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0543
import Theorems.hex_20.hex_09.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0544
import Theorems.hex_4f.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0545
import Theorems.hex_07.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0546
import Theorems.hex_67.hex_52.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0547
import Theorems.hex_d1.hex_67.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0548
import Theorems.hex_9e.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0549
import Theorems.hex_c6.hex_63.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0550

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_s22` (blocks [52970500, 52971000)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52970500 <= b) (hhi : b < 52971000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52970760 with h12 | h12
  · rcases Nat.lt_or_ge b 52970640 with h6 | h6
    · rcases Nat.lt_or_ge b 52970580 with h3 | h3
      · rcases Nat.lt_or_ge b 52970540 with h1 | h1
        · rcases Nat.lt_or_ge b 52970520 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0526 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0527 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52970560 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0528 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0529 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52970620 with h5 | h5
        · rcases Nat.lt_or_ge b 52970600 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0530 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0531 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0532 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52970700 with h9 | h9
      · rcases Nat.lt_or_ge b 52970680 with h8 | h8
        · rcases Nat.lt_or_ge b 52970660 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0533 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0534 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0535 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52970740 with h11 | h11
        · rcases Nat.lt_or_ge b 52970720 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0536 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0537 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0538 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52970880 with h18 | h18
    · rcases Nat.lt_or_ge b 52970820 with h15 | h15
      · rcases Nat.lt_or_ge b 52970800 with h14 | h14
        · rcases Nat.lt_or_ge b 52970780 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0539 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0540 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0541 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52970860 with h17 | h17
        · rcases Nat.lt_or_ge b 52970840 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0542 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0543 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0544 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52970940 with h21 | h21
      · rcases Nat.lt_or_ge b 52970920 with h20 | h20
        · rcases Nat.lt_or_ge b 52970900 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0545 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0546 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0547 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52970980 with h23 | h23
        · rcases Nat.lt_or_ge b 52970960 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0548 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0549 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0550 b hb (by omega) (by omega)
