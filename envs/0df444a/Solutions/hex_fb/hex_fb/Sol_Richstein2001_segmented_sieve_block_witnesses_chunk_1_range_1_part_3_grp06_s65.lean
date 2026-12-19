-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_s65
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-18T13:03:19.422491+00:00
-- url     : https://prove2.me/submissions/be8102e2-3f90-4602-8a8b-485ff6fc2124

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_35.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1601
import Theorems.hex_76.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1602
import Theorems.hex_99.hex_98.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1603
import Theorems.hex_8f.hex_14.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1604
import Theorems.hex_66.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1605
import Theorems.hex_a4.hex_04.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1606
import Theorems.hex_9f.hex_c5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1607
import Theorems.hex_e7.hex_f8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1608
import Theorems.hex_37.hex_99.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1609
import Theorems.hex_31.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1610
import Theorems.hex_af.hex_54.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1611
import Theorems.hex_0b.hex_fc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1612
import Theorems.hex_de.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1613
import Theorems.hex_01.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1614
import Theorems.hex_d8.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1615
import Theorems.hex_0d.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1616
import Theorems.hex_91.hex_26.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1617
import Theorems.hex_4d.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1618
import Theorems.hex_af.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1619
import Theorems.hex_9d.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1620
import Theorems.hex_23.hex_62.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1621
import Theorems.hex_15.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1622
import Theorems.hex_a3.hex_21.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1623
import Theorems.hex_f1.hex_ef.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1624
import Theorems.hex_4c.hex_85.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1625

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_s65` (blocks [52232000, 52232500)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52232000 <= b) (hhi : b < 52232500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52232260 with h12 | h12
  · rcases Nat.lt_or_ge b 52232140 with h6 | h6
    · rcases Nat.lt_or_ge b 52232080 with h3 | h3
      · rcases Nat.lt_or_ge b 52232040 with h1 | h1
        · rcases Nat.lt_or_ge b 52232020 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1601 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1602 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52232060 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1603 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1604 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52232120 with h5 | h5
        · rcases Nat.lt_or_ge b 52232100 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1605 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1606 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1607 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52232200 with h9 | h9
      · rcases Nat.lt_or_ge b 52232180 with h8 | h8
        · rcases Nat.lt_or_ge b 52232160 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1608 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1609 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1610 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52232240 with h11 | h11
        · rcases Nat.lt_or_ge b 52232220 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1611 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1612 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1613 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52232380 with h18 | h18
    · rcases Nat.lt_or_ge b 52232320 with h15 | h15
      · rcases Nat.lt_or_ge b 52232300 with h14 | h14
        · rcases Nat.lt_or_ge b 52232280 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1614 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1615 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1616 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52232360 with h17 | h17
        · rcases Nat.lt_or_ge b 52232340 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1617 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1618 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1619 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52232440 with h21 | h21
      · rcases Nat.lt_or_ge b 52232420 with h20 | h20
        · rcases Nat.lt_or_ge b 52232400 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1620 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1621 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1622 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52232480 with h23 | h23
        · rcases Nat.lt_or_ge b 52232460 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1623 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1624 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1625 b hb (by omega) (by omega)
