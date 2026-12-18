-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_s78
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-18T04:54:51.254248+00:00
-- url     : https://prove2.me/submissions/54a1f9e5-41a9-4fab-989c-c3c7977548d6

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_5c.hex_9d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_v2_k1926
import Theorems.hex_6e.hex_b2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_v2_k1927
import Theorems.hex_bb.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_v2_k1928
import Theorems.hex_cf.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_v2_k1929
import Theorems.hex_be.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_v2_k1930
import Theorems.hex_90.hex_30.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_v2_k1931
import Theorems.hex_09.hex_43.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_v2_k1932
import Theorems.hex_61.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_v2_k1933
import Theorems.hex_c4.hex_07.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_v2_k1934
import Theorems.hex_84.hex_48.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_v2_k1935
import Theorems.hex_71.hex_5f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_v2_k1936
import Theorems.hex_23.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_v2_k1937
import Theorems.hex_2f.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_v2_k1938
import Theorems.hex_1a.hex_a6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_v2_k1939
import Theorems.hex_b3.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_v2_k1940
import Theorems.hex_76.hex_f6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_v2_k1941
import Theorems.hex_bf.hex_02.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_v2_k1942
import Theorems.hex_60.hex_34.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_v2_k1943
import Theorems.hex_4c.hex_c2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_v2_k1944
import Theorems.hex_a8.hex_08.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_v2_k1945
import Theorems.hex_6b.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_v2_k1946
import Theorems.hex_e4.hex_66.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_v2_k1947
import Theorems.hex_e7.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_v2_k1948
import Theorems.hex_23.hex_66.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_v2_k1949
import Theorems.hex_dc.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_v2_k1950

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_s78` (blocks [52798500, 52799000)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52798500 <= b) (hhi : b < 52799000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52798760 with h12 | h12
  · rcases Nat.lt_or_ge b 52798640 with h6 | h6
    · rcases Nat.lt_or_ge b 52798580 with h3 | h3
      · rcases Nat.lt_or_ge b 52798540 with h1 | h1
        · rcases Nat.lt_or_ge b 52798520 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_v2_k1926 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_v2_k1927 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52798560 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_v2_k1928 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_v2_k1929 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52798620 with h5 | h5
        · rcases Nat.lt_or_ge b 52798600 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_v2_k1930 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_v2_k1931 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_v2_k1932 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52798700 with h9 | h9
      · rcases Nat.lt_or_ge b 52798680 with h8 | h8
        · rcases Nat.lt_or_ge b 52798660 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_v2_k1933 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_v2_k1934 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_v2_k1935 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52798740 with h11 | h11
        · rcases Nat.lt_or_ge b 52798720 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_v2_k1936 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_v2_k1937 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_v2_k1938 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52798880 with h18 | h18
    · rcases Nat.lt_or_ge b 52798820 with h15 | h15
      · rcases Nat.lt_or_ge b 52798800 with h14 | h14
        · rcases Nat.lt_or_ge b 52798780 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_v2_k1939 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_v2_k1940 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_v2_k1941 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52798860 with h17 | h17
        · rcases Nat.lt_or_ge b 52798840 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_v2_k1942 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_v2_k1943 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_v2_k1944 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52798940 with h21 | h21
      · rcases Nat.lt_or_ge b 52798920 with h20 | h20
        · rcases Nat.lt_or_ge b 52798900 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_v2_k1945 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_v2_k1946 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_v2_k1947 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52798980 with h23 | h23
        · rcases Nat.lt_or_ge b 52798960 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_v2_k1948 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_v2_k1949 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_v2_k1950 b hb (by omega) (by omega)
