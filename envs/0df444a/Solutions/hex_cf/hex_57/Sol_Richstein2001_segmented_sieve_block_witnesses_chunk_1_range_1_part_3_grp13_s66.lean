-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s66
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-18T05:54:55.704611+00:00
-- url     : https://prove2.me/submissions/96f0c4b9-66b6-49b5-aba7-15455ed19788

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_7a.hex_e7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k1626
import Theorems.hex_30.hex_42.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k1627
import Theorems.hex_be.hex_4d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k1628
import Theorems.hex_67.hex_94.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k1629
import Theorems.hex_0b.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k1630
import Theorems.hex_3f.hex_5e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k1631
import Theorems.hex_fd.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k1632
import Theorems.hex_c0.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k1633
import Theorems.hex_34.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k1634
import Theorems.hex_1a.hex_02.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k1635
import Theorems.hex_aa.hex_6d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k1636
import Theorems.hex_5d.hex_ad.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k1637
import Theorems.hex_19.hex_38.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k1638
import Theorems.hex_16.hex_5b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k1639
import Theorems.hex_98.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k1640
import Theorems.hex_82.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k1641
import Theorems.hex_88.hex_65.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k1642
import Theorems.hex_b9.hex_e7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k1643
import Theorems.hex_fb.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k1644
import Theorems.hex_9e.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k1645
import Theorems.hex_04.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k1646
import Theorems.hex_6b.hex_d0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k1647
import Theorems.hex_19.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k1648
import Theorems.hex_44.hex_fb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k1649
import Theorems.hex_72.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k1650

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s66` (blocks [52512500, 52513000)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52512500 <= b) (hhi : b < 52513000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52512760 with h12 | h12
  · rcases Nat.lt_or_ge b 52512640 with h6 | h6
    · rcases Nat.lt_or_ge b 52512580 with h3 | h3
      · rcases Nat.lt_or_ge b 52512540 with h1 | h1
        · rcases Nat.lt_or_ge b 52512520 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k1626 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k1627 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52512560 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k1628 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k1629 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52512620 with h5 | h5
        · rcases Nat.lt_or_ge b 52512600 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k1630 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k1631 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k1632 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52512700 with h9 | h9
      · rcases Nat.lt_or_ge b 52512680 with h8 | h8
        · rcases Nat.lt_or_ge b 52512660 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k1633 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k1634 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k1635 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52512740 with h11 | h11
        · rcases Nat.lt_or_ge b 52512720 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k1636 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k1637 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k1638 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52512880 with h18 | h18
    · rcases Nat.lt_or_ge b 52512820 with h15 | h15
      · rcases Nat.lt_or_ge b 52512800 with h14 | h14
        · rcases Nat.lt_or_ge b 52512780 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k1639 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k1640 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k1641 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52512860 with h17 | h17
        · rcases Nat.lt_or_ge b 52512840 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k1642 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k1643 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k1644 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52512940 with h21 | h21
      · rcases Nat.lt_or_ge b 52512920 with h20 | h20
        · rcases Nat.lt_or_ge b 52512900 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k1645 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k1646 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k1647 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52512980 with h23 | h23
        · rcases Nat.lt_or_ge b 52512960 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k1648 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k1649 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k1650 b hb (by omega) (by omega)
