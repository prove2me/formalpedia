-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_s79
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-17T19:20:45.196639+00:00
-- url     : https://prove2.me/submissions/25a78565-7366-4b9e-b437-78538869ea51
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_5c.hex_39.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1951
import Theorems.hex_15.hex_b1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1952
import Theorems.hex_35.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1953
import Theorems.hex_01.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1954
import Theorems.hex_df.hex_23.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1955
import Theorems.hex_40.hex_14.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1956
import Theorems.hex_ef.hex_d0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1957
import Theorems.hex_11.hex_63.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1958
import Theorems.hex_77.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1959
import Theorems.hex_b6.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1960
import Theorems.hex_f7.hex_6b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1961
import Theorems.hex_59.hex_62.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1962
import Theorems.hex_f1.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1963
import Theorems.hex_7a.hex_f9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1964
import Theorems.hex_b3.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1965
import Theorems.hex_3e.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1966
import Theorems.hex_38.hex_14.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1967
import Theorems.hex_9f.hex_99.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1968
import Theorems.hex_f6.hex_7e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1969
import Theorems.hex_34.hex_9c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1970
import Theorems.hex_ad.hex_a6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1971
import Theorems.hex_55.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1972
import Theorems.hex_bf.hex_7b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1973
import Theorems.hex_5d.hex_2c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1974
import Theorems.hex_c1.hex_ec.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1975

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_s79` (blocks [52799000, 52799500)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52799000 <= b) (hhi : b < 52799500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52799260 with h12 | h12
  · rcases Nat.lt_or_ge b 52799140 with h6 | h6
    · rcases Nat.lt_or_ge b 52799080 with h3 | h3
      · rcases Nat.lt_or_ge b 52799040 with h1 | h1
        · rcases Nat.lt_or_ge b 52799020 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1951 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1952 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52799060 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1953 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1954 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52799120 with h5 | h5
        · rcases Nat.lt_or_ge b 52799100 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1955 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1956 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1957 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52799200 with h9 | h9
      · rcases Nat.lt_or_ge b 52799180 with h8 | h8
        · rcases Nat.lt_or_ge b 52799160 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1958 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1959 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1960 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52799240 with h11 | h11
        · rcases Nat.lt_or_ge b 52799220 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1961 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1962 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1963 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52799380 with h18 | h18
    · rcases Nat.lt_or_ge b 52799320 with h15 | h15
      · rcases Nat.lt_or_ge b 52799300 with h14 | h14
        · rcases Nat.lt_or_ge b 52799280 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1964 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1965 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1966 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52799360 with h17 | h17
        · rcases Nat.lt_or_ge b 52799340 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1967 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1968 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1969 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52799440 with h21 | h21
      · rcases Nat.lt_or_ge b 52799420 with h20 | h20
        · rcases Nat.lt_or_ge b 52799400 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1970 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1971 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1972 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52799480 with h23 | h23
        · rcases Nat.lt_or_ge b 52799460 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1973 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1974 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1975 b hb (by omega) (by omega)
