-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_s72
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-19T06:08:12.93803+00:00
-- url     : https://prove2.me/submissions/c6968126-adf7-41ff-8c62-5b35fc990b58

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_98.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1776
import Theorems.hex_4e.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1777
import Theorems.hex_a2.hex_a6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1778
import Theorems.hex_bf.hex_69.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1779
import Theorems.hex_87.hex_85.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1780
import Theorems.hex_37.hex_78.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1781
import Theorems.hex_a6.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1782
import Theorems.hex_8b.hex_9f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1783
import Theorems.hex_31.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1784
import Theorems.hex_b2.hex_ad.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1785
import Theorems.hex_34.hex_60.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1786
import Theorems.hex_26.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1787
import Theorems.hex_84.hex_df.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1788
import Theorems.hex_a7.hex_bf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1789
import Theorems.hex_bd.hex_b1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1790
import Theorems.hex_4c.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1791
import Theorems.hex_d6.hex_f1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1792
import Theorems.hex_fe.hex_c3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1793
import Theorems.hex_b6.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1794
import Theorems.hex_d9.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1795
import Theorems.hex_dc.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1796
import Theorems.hex_86.hex_27.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1797
import Theorems.hex_41.hex_00.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1798
import Theorems.hex_11.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1799
import Theorems.hex_43.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1800

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_s72` (blocks [52235500, 52236000)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52235500 <= b) (hhi : b < 52236000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52235760 with h12 | h12
  · rcases Nat.lt_or_ge b 52235640 with h6 | h6
    · rcases Nat.lt_or_ge b 52235580 with h3 | h3
      · rcases Nat.lt_or_ge b 52235540 with h1 | h1
        · rcases Nat.lt_or_ge b 52235520 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1776 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1777 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52235560 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1778 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1779 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52235620 with h5 | h5
        · rcases Nat.lt_or_ge b 52235600 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1780 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1781 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1782 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52235700 with h9 | h9
      · rcases Nat.lt_or_ge b 52235680 with h8 | h8
        · rcases Nat.lt_or_ge b 52235660 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1783 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1784 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1785 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52235740 with h11 | h11
        · rcases Nat.lt_or_ge b 52235720 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1786 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1787 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1788 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52235880 with h18 | h18
    · rcases Nat.lt_or_ge b 52235820 with h15 | h15
      · rcases Nat.lt_or_ge b 52235800 with h14 | h14
        · rcases Nat.lt_or_ge b 52235780 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1789 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1790 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1791 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52235860 with h17 | h17
        · rcases Nat.lt_or_ge b 52235840 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1792 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1793 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1794 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52235940 with h21 | h21
      · rcases Nat.lt_or_ge b 52235920 with h20 | h20
        · rcases Nat.lt_or_ge b 52235900 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1795 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1796 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1797 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52235980 with h23 | h23
        · rcases Nat.lt_or_ge b 52235960 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1798 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1799 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1800 b hb (by omega) (by omega)
