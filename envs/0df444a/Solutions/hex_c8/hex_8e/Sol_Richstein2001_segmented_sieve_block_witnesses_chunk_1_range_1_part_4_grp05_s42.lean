-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_s42
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-19T08:10:53.405803+00:00
-- url     : https://prove2.me/submissions/320cfdd1-69c7-4855-850e-2e01c560e754

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_d3.hex_eb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1026
import Theorems.hex_f1.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1027
import Theorems.hex_e2.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1028
import Theorems.hex_e5.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1029
import Theorems.hex_b0.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1030
import Theorems.hex_ce.hex_62.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1031
import Theorems.hex_8c.hex_62.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1032
import Theorems.hex_ea.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1033
import Theorems.hex_ff.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1034
import Theorems.hex_b4.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1035
import Theorems.hex_70.hex_df.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1036
import Theorems.hex_34.hex_4d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1037
import Theorems.hex_08.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1038
import Theorems.hex_ad.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1039
import Theorems.hex_1b.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1040
import Theorems.hex_21.hex_8e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1041
import Theorems.hex_37.hex_bf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1042
import Theorems.hex_db.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1043
import Theorems.hex_8a.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1044
import Theorems.hex_66.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1045
import Theorems.hex_c7.hex_f8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1046
import Theorems.hex_5b.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1047
import Theorems.hex_c6.hex_69.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1048
import Theorems.hex_ce.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1049
import Theorems.hex_92.hex_48.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1050

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_s42` (blocks [53180500, 53181000)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 53180500 <= b) (hhi : b < 53181000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 53180760 with h12 | h12
  · rcases Nat.lt_or_ge b 53180640 with h6 | h6
    · rcases Nat.lt_or_ge b 53180580 with h3 | h3
      · rcases Nat.lt_or_ge b 53180540 with h1 | h1
        · rcases Nat.lt_or_ge b 53180520 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1026 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1027 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 53180560 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1028 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1029 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53180620 with h5 | h5
        · rcases Nat.lt_or_ge b 53180600 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1030 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1031 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1032 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 53180700 with h9 | h9
      · rcases Nat.lt_or_ge b 53180680 with h8 | h8
        · rcases Nat.lt_or_ge b 53180660 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1033 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1034 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1035 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53180740 with h11 | h11
        · rcases Nat.lt_or_ge b 53180720 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1036 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1037 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1038 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 53180880 with h18 | h18
    · rcases Nat.lt_or_ge b 53180820 with h15 | h15
      · rcases Nat.lt_or_ge b 53180800 with h14 | h14
        · rcases Nat.lt_or_ge b 53180780 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1039 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1040 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1041 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53180860 with h17 | h17
        · rcases Nat.lt_or_ge b 53180840 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1042 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1043 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1044 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 53180940 with h21 | h21
      · rcases Nat.lt_or_ge b 53180920 with h20 | h20
        · rcases Nat.lt_or_ge b 53180900 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1045 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1046 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1047 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53180980 with h23 | h23
        · rcases Nat.lt_or_ge b 53180960 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1048 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1049 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1050 b hb (by omega) (by omega)
