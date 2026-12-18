-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s78
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-18T10:18:25.909238+00:00
-- url     : https://prove2.me/submissions/2aa212b5-00ff-4948-a5e1-da70f5b0b071

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_dd.hex_62.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1926
import Theorems.hex_8a.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1927
import Theorems.hex_dc.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1928
import Theorems.hex_9f.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1929
import Theorems.hex_1f.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1930
import Theorems.hex_ee.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1931
import Theorems.hex_d1.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1932
import Theorems.hex_4d.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1933
import Theorems.hex_60.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1934
import Theorems.hex_39.hex_65.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1935
import Theorems.hex_9f.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1936
import Theorems.hex_2d.hex_fa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1937
import Theorems.hex_08.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1938
import Theorems.hex_b9.hex_bb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1939
import Theorems.hex_a1.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1940
import Theorems.hex_d8.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1941
import Theorems.hex_6f.hex_7b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1942
import Theorems.hex_41.hex_ca.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1943
import Theorems.hex_d0.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1944
import Theorems.hex_9c.hex_da.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1945
import Theorems.hex_80.hex_b0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1946
import Theorems.hex_aa.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1947
import Theorems.hex_b0.hex_ea.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1948
import Theorems.hex_c8.hex_2b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1949
import Theorems.hex_2a.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1950

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s78` (blocks [52398500, 52399000)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52398500 <= b) (hhi : b < 52399000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52398760 with h12 | h12
  · rcases Nat.lt_or_ge b 52398640 with h6 | h6
    · rcases Nat.lt_or_ge b 52398580 with h3 | h3
      · rcases Nat.lt_or_ge b 52398540 with h1 | h1
        · rcases Nat.lt_or_ge b 52398520 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1926 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1927 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52398560 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1928 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1929 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52398620 with h5 | h5
        · rcases Nat.lt_or_ge b 52398600 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1930 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1931 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1932 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52398700 with h9 | h9
      · rcases Nat.lt_or_ge b 52398680 with h8 | h8
        · rcases Nat.lt_or_ge b 52398660 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1933 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1934 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1935 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52398740 with h11 | h11
        · rcases Nat.lt_or_ge b 52398720 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1936 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1937 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1938 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52398880 with h18 | h18
    · rcases Nat.lt_or_ge b 52398820 with h15 | h15
      · rcases Nat.lt_or_ge b 52398800 with h14 | h14
        · rcases Nat.lt_or_ge b 52398780 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1939 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1940 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1941 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52398860 with h17 | h17
        · rcases Nat.lt_or_ge b 52398840 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1942 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1943 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1944 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52398940 with h21 | h21
      · rcases Nat.lt_or_ge b 52398920 with h20 | h20
        · rcases Nat.lt_or_ge b 52398900 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1945 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1946 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1947 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52398980 with h23 | h23
        · rcases Nat.lt_or_ge b 52398960 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1948 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1949 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1950 b hb (by omega) (by omega)
