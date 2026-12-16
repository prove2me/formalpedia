-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_s02
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-16T06:13:02.57735+00:00
-- url     : https://prove2.me/submissions/4e8c58bf-9d1b-4054-b56c-18d9903e577b

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_d1.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0026
import Theorems.hex_6b.hex_7c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0027
import Theorems.hex_e4.hex_c3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0028
import Theorems.hex_64.hex_85.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0029
import Theorems.hex_a9.hex_bb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0030
import Theorems.hex_b7.hex_27.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0031
import Theorems.hex_30.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0032
import Theorems.hex_ed.hex_9f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0033
import Theorems.hex_ff.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0034
import Theorems.hex_af.hex_3d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0035
import Theorems.hex_91.hex_df.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0036
import Theorems.hex_ab.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0037
import Theorems.hex_41.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0038
import Theorems.hex_a0.hex_ad.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0039
import Theorems.hex_32.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0040
import Theorems.hex_d5.hex_a6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0041
import Theorems.hex_a3.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0042
import Theorems.hex_1a.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0043
import Theorems.hex_29.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0044
import Theorems.hex_e1.hex_48.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0045
import Theorems.hex_8d.hex_f6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0046
import Theorems.hex_49.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0047
import Theorems.hex_d7.hex_e5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0048
import Theorems.hex_24.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0049
import Theorems.hex_17.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0050

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_s02` (blocks [52960500, 52961000)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52960500 <= b) (hhi : b < 52961000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52960760 with h12 | h12
  · rcases Nat.lt_or_ge b 52960640 with h6 | h6
    · rcases Nat.lt_or_ge b 52960580 with h3 | h3
      · rcases Nat.lt_or_ge b 52960540 with h1 | h1
        · rcases Nat.lt_or_ge b 52960520 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0026 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0027 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52960560 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0028 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0029 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52960620 with h5 | h5
        · rcases Nat.lt_or_ge b 52960600 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0030 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0031 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0032 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52960700 with h9 | h9
      · rcases Nat.lt_or_ge b 52960680 with h8 | h8
        · rcases Nat.lt_or_ge b 52960660 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0033 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0034 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0035 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52960740 with h11 | h11
        · rcases Nat.lt_or_ge b 52960720 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0036 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0037 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0038 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52960880 with h18 | h18
    · rcases Nat.lt_or_ge b 52960820 with h15 | h15
      · rcases Nat.lt_or_ge b 52960800 with h14 | h14
        · rcases Nat.lt_or_ge b 52960780 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0039 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0040 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0041 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52960860 with h17 | h17
        · rcases Nat.lt_or_ge b 52960840 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0042 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0043 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0044 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52960940 with h21 | h21
      · rcases Nat.lt_or_ge b 52960920 with h20 | h20
        · rcases Nat.lt_or_ge b 52960900 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0045 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0046 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0047 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52960980 with h23 | h23
        · rcases Nat.lt_or_ge b 52960960 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0048 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0049 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_k0050 b hb (by omega) (by omega)
