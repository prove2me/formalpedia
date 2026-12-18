-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_s77
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-18T06:30:26.652708+00:00
-- url     : https://prove2.me/submissions/86f0bf26-2b51-4818-87e7-67045036d1ff

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_a0.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1901
import Theorems.hex_00.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1902
import Theorems.hex_b8.hex_6d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1903
import Theorems.hex_a2.hex_c7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1904
import Theorems.hex_79.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1905
import Theorems.hex_e9.hex_5b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1906
import Theorems.hex_df.hex_7c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1907
import Theorems.hex_c1.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1908
import Theorems.hex_06.hex_e5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1909
import Theorems.hex_30.hex_5e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1910
import Theorems.hex_99.hex_11.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1911
import Theorems.hex_b0.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1912
import Theorems.hex_f5.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1913
import Theorems.hex_55.hex_21.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1914
import Theorems.hex_b5.hex_78.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1915
import Theorems.hex_a2.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1916
import Theorems.hex_38.hex_fc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1917
import Theorems.hex_a3.hex_43.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1918
import Theorems.hex_f5.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1919
import Theorems.hex_3f.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1920
import Theorems.hex_7e.hex_c0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1921
import Theorems.hex_b9.hex_99.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1922
import Theorems.hex_14.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1923
import Theorems.hex_9a.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1924
import Theorems.hex_7c.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1925

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_s77` (blocks [52598000, 52598500)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52598000 <= b) (hhi : b < 52598500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52598260 with h12 | h12
  · rcases Nat.lt_or_ge b 52598140 with h6 | h6
    · rcases Nat.lt_or_ge b 52598080 with h3 | h3
      · rcases Nat.lt_or_ge b 52598040 with h1 | h1
        · rcases Nat.lt_or_ge b 52598020 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1901 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1902 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52598060 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1903 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1904 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52598120 with h5 | h5
        · rcases Nat.lt_or_ge b 52598100 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1905 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1906 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1907 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52598200 with h9 | h9
      · rcases Nat.lt_or_ge b 52598180 with h8 | h8
        · rcases Nat.lt_or_ge b 52598160 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1908 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1909 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1910 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52598240 with h11 | h11
        · rcases Nat.lt_or_ge b 52598220 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1911 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1912 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1913 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52598380 with h18 | h18
    · rcases Nat.lt_or_ge b 52598320 with h15 | h15
      · rcases Nat.lt_or_ge b 52598300 with h14 | h14
        · rcases Nat.lt_or_ge b 52598280 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1914 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1915 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1916 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52598360 with h17 | h17
        · rcases Nat.lt_or_ge b 52598340 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1917 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1918 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1919 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52598440 with h21 | h21
      · rcases Nat.lt_or_ge b 52598420 with h20 | h20
        · rcases Nat.lt_or_ge b 52598400 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1920 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1921 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1922 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52598480 with h23 | h23
        · rcases Nat.lt_or_ge b 52598460 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1923 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1924 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1925 b hb (by omega) (by omega)
