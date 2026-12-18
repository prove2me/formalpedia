-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s69
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-18T09:38:24.008833+00:00
-- url     : https://prove2.me/submissions/69223ef0-d7c7-4b46-a15d-73006d569b4c

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_f3.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1701
import Theorems.hex_b8.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1702
import Theorems.hex_55.hex_38.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1703
import Theorems.hex_65.hex_c0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1704
import Theorems.hex_35.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1705
import Theorems.hex_d5.hex_a7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1706
import Theorems.hex_6a.hex_ab.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1707
import Theorems.hex_5c.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1708
import Theorems.hex_06.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1709
import Theorems.hex_af.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1710
import Theorems.hex_35.hex_70.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1711
import Theorems.hex_a8.hex_c6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1712
import Theorems.hex_c8.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1713
import Theorems.hex_bf.hex_c0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1714
import Theorems.hex_5a.hex_b3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1715
import Theorems.hex_ce.hex_41.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1716
import Theorems.hex_b6.hex_1b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1717
import Theorems.hex_17.hex_0b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1718
import Theorems.hex_35.hex_b1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1719
import Theorems.hex_12.hex_e6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1720
import Theorems.hex_70.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1721
import Theorems.hex_c3.hex_5d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1722
import Theorems.hex_17.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1723
import Theorems.hex_e6.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1724
import Theorems.hex_14.hex_21.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1725

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s69` (blocks [52394000, 52394500)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52394000 <= b) (hhi : b < 52394500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52394260 with h12 | h12
  · rcases Nat.lt_or_ge b 52394140 with h6 | h6
    · rcases Nat.lt_or_ge b 52394080 with h3 | h3
      · rcases Nat.lt_or_ge b 52394040 with h1 | h1
        · rcases Nat.lt_or_ge b 52394020 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1701 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1702 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52394060 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1703 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1704 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52394120 with h5 | h5
        · rcases Nat.lt_or_ge b 52394100 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1705 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1706 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1707 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52394200 with h9 | h9
      · rcases Nat.lt_or_ge b 52394180 with h8 | h8
        · rcases Nat.lt_or_ge b 52394160 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1708 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1709 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1710 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52394240 with h11 | h11
        · rcases Nat.lt_or_ge b 52394220 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1711 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1712 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1713 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52394380 with h18 | h18
    · rcases Nat.lt_or_ge b 52394320 with h15 | h15
      · rcases Nat.lt_or_ge b 52394300 with h14 | h14
        · rcases Nat.lt_or_ge b 52394280 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1714 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1715 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1716 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52394360 with h17 | h17
        · rcases Nat.lt_or_ge b 52394340 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1717 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1718 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1719 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52394440 with h21 | h21
      · rcases Nat.lt_or_ge b 52394420 with h20 | h20
        · rcases Nat.lt_or_ge b 52394400 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1720 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1721 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1722 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52394480 with h23 | h23
        · rcases Nat.lt_or_ge b 52394460 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1723 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1724 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1725 b hb (by omega) (by omega)
