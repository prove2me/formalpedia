-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_s20
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-02T23:37:54.535388+00:00
-- url     : https://prove2.me/submissions/5c255574-c0bb-4307-84c1-4df42ac2131b

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_eb.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0951
import Theorems.hex_8f.hex_58.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0952
import Theorems.hex_4a.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0953
import Theorems.hex_6e.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0954
import Theorems.hex_0c.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0955
import Theorems.hex_10.hex_b1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0956
import Theorems.hex_57.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0957
import Theorems.hex_47.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0958
import Theorems.hex_ea.hex_29.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0959
import Theorems.hex_37.hex_0b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0960
import Theorems.hex_89.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0961
import Theorems.hex_ca.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0962
import Theorems.hex_be.hex_88.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0963
import Theorems.hex_33.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0964
import Theorems.hex_71.hex_21.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0965
import Theorems.hex_04.hex_07.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0966
import Theorems.hex_0d.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0967
import Theorems.hex_3b.hex_5e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0968
import Theorems.hex_f7.hex_38.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0969
import Theorems.hex_a8.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0970
import Theorems.hex_38.hex_08.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0971
import Theorems.hex_04.hex_95.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0972
import Theorems.hex_7f.hex_bd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0973
import Theorems.hex_8a.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0974
import Theorems.hex_53.hex_b3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0975
import Theorems.hex_33.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0976
import Theorems.hex_b7.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0977
import Theorems.hex_bc.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0978
import Theorems.hex_da.hex_cd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0979
import Theorems.hex_6a.hex_fa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0980
import Theorems.hex_d7.hex_3d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0981
import Theorems.hex_1c.hex_f3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0982
import Theorems.hex_50.hex_21.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0983
import Theorems.hex_83.hex_f1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0984
import Theorems.hex_a9.hex_23.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0985
import Theorems.hex_8c.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0986
import Theorems.hex_54.hex_23.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0987
import Theorems.hex_7d.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0988
import Theorems.hex_87.hex_e3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0989
import Theorems.hex_b0.hex_b1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0990
import Theorems.hex_92.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0991
import Theorems.hex_69.hex_34.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0992
import Theorems.hex_dd.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0993
import Theorems.hex_c7.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0994
import Theorems.hex_59.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0995
import Theorems.hex_c8.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0996
import Theorems.hex_f1.hex_df.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0997
import Theorems.hex_1c.hex_ee.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0998
import Theorems.hex_b9.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0999
import Theorems.hex_45.hex_c0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k1000

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_s20` (blocks [50267000, 50267500)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50267000 <= b) (hhi : b < 50267500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 50267250 with h24 | h24
  · rcases Nat.lt_or_ge b 50267130 with h12 | h12
    · rcases Nat.lt_or_ge b 50267070 with h6 | h6
      · rcases Nat.lt_or_ge b 50267040 with h3 | h3
        · rcases Nat.lt_or_ge b 50267020 with h1 | h1
          · rcases Nat.lt_or_ge b 50267010 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0951 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0952 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 50267030 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0953 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0954 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50267060 with h5 | h5
          · rcases Nat.lt_or_ge b 50267050 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0955 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0956 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0957 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50267100 with h9 | h9
        · rcases Nat.lt_or_ge b 50267090 with h8 | h8
          · rcases Nat.lt_or_ge b 50267080 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0958 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0959 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0960 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50267120 with h11 | h11
          · rcases Nat.lt_or_ge b 50267110 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0961 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0962 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0963 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50267190 with h18 | h18
      · rcases Nat.lt_or_ge b 50267160 with h15 | h15
        · rcases Nat.lt_or_ge b 50267150 with h14 | h14
          · rcases Nat.lt_or_ge b 50267140 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0964 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0965 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0966 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50267180 with h17 | h17
          · rcases Nat.lt_or_ge b 50267170 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0967 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0968 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0969 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50267220 with h21 | h21
        · rcases Nat.lt_or_ge b 50267210 with h20 | h20
          · rcases Nat.lt_or_ge b 50267200 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0970 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0971 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0972 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50267240 with h23 | h23
          · rcases Nat.lt_or_ge b 50267230 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0973 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0974 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0975 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 50267380 with h37 | h37
    · rcases Nat.lt_or_ge b 50267320 with h31 | h31
      · rcases Nat.lt_or_ge b 50267290 with h28 | h28
        · rcases Nat.lt_or_ge b 50267270 with h26 | h26
          · rcases Nat.lt_or_ge b 50267260 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0976 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0977 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 50267280 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0978 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0979 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50267310 with h30 | h30
          · rcases Nat.lt_or_ge b 50267300 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0980 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0981 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0982 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50267350 with h34 | h34
        · rcases Nat.lt_or_ge b 50267340 with h33 | h33
          · rcases Nat.lt_or_ge b 50267330 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0983 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0984 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0985 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50267370 with h36 | h36
          · rcases Nat.lt_or_ge b 50267360 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0986 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0987 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0988 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50267440 with h43 | h43
      · rcases Nat.lt_or_ge b 50267410 with h40 | h40
        · rcases Nat.lt_or_ge b 50267400 with h39 | h39
          · rcases Nat.lt_or_ge b 50267390 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0989 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0990 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0991 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50267430 with h42 | h42
          · rcases Nat.lt_or_ge b 50267420 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0992 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0993 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0994 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50267470 with h46 | h46
        · rcases Nat.lt_or_ge b 50267460 with h45 | h45
          · rcases Nat.lt_or_ge b 50267450 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0995 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0996 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0997 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50267490 with h48 | h48
          · rcases Nat.lt_or_ge b 50267480 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0998 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0999 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k1000 b hb (by omega) (by omega)
