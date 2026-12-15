-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:08:20.557272+00:00
-- url     : https://prove2.me/submissions/4174e5b6-b0cc-4974-b8a3-1882514809dc

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_95.hex_11.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s01
import Theorems.hex_98.hex_27.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s02
import Theorems.hex_8d.hex_80.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s03
import Theorems.hex_a5.hex_a7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s04
import Theorems.hex_80.hex_2c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s05
import Theorems.hex_0c.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s06
import Theorems.hex_cf.hex_ee.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s07
import Theorems.hex_5c.hex_e6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s08
import Theorems.hex_48.hex_b0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s09
import Theorems.hex_3c.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s10
import Theorems.hex_35.hex_85.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s11
import Theorems.hex_e0.hex_c7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s12
import Theorems.hex_9b.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s13
import Theorems.hex_33.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s14
import Theorems.hex_42.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s15
import Theorems.hex_0d.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s16
import Theorems.hex_5a.hex_26.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s17
import Theorems.hex_e2.hex_98.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s18
import Theorems.hex_1f.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s19
import Theorems.hex_a8.hex_4d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s20
import Theorems.hex_c4.hex_b1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s21
import Theorems.hex_13.hex_5f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s22
import Theorems.hex_21.hex_d1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s23
import Theorems.hex_17.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s24
import Theorems.hex_32.hex_ca.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s25
import Theorems.hex_a9.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s26
import Theorems.hex_4e.hex_f7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s27
import Theorems.hex_36.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s28
import Theorems.hex_83.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s29
import Theorems.hex_cb.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s30
import Theorems.hex_85.hex_c0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s31
import Theorems.hex_77.hex_66.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s32
import Theorems.hex_b2.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s33
import Theorems.hex_df.hex_6a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s34
import Theorems.hex_d1.hex_fa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s35
import Theorems.hex_7e.hex_e1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s36
import Theorems.hex_d5.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s37
import Theorems.hex_61.hex_fb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s38
import Theorems.hex_7f.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s39
import Theorems.hex_e7.hex_39.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s40
import Theorems.hex_2c.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s41
import Theorems.hex_b6.hex_fc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s42
import Theorems.hex_91.hex_85.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s43
import Theorems.hex_18.hex_26.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s44
import Theorems.hex_7f.hex_04.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s45
import Theorems.hex_a1.hex_fb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s46
import Theorems.hex_11.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s47
import Theorems.hex_d4.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s48
import Theorems.hex_6a.hex_0b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s49
import Theorems.hex_b9.hex_7e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s50
import Theorems.hex_43.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s51
import Theorems.hex_d9.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s52
import Theorems.hex_2d.hex_bd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s53
import Theorems.hex_aa.hex_57.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s54
import Theorems.hex_b2.hex_e2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s55
import Theorems.hex_cf.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s56
import Theorems.hex_34.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s57
import Theorems.hex_44.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s58
import Theorems.hex_64.hex_b3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s59
import Theorems.hex_5e.hex_ca.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s60
import Theorems.hex_fd.hex_22.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s61
import Theorems.hex_2b.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s62
import Theorems.hex_fe.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s63
import Theorems.hex_b6.hex_48.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s64
import Theorems.hex_6d.hex_3f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s65
import Theorems.hex_87.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s66
import Theorems.hex_db.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s67
import Theorems.hex_de.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s68
import Theorems.hex_f9.hex_04.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s69
import Theorems.hex_93.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s70
import Theorems.hex_0e.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s71
import Theorems.hex_27.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s72
import Theorems.hex_87.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s73
import Theorems.hex_2d.hex_2b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s74
import Theorems.hex_20.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s75
import Theorems.hex_c7.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s76
import Theorems.hex_1d.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s77
import Theorems.hex_4f.hex_39.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s78
import Theorems.hex_81.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s79
import Theorems.hex_83.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s80

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51240000 <= b) (hhi : b < 51280000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51260000 : b < 51260000 then
    if h_51250000 : b < 51250000 then
      if h_51245000 : b < 51245000 then
        if h_51242500 : b < 51242500 then
          if h_51241000 : b < 51241000 then
            if h_51240500 : b < 51240500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s01 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s02 b hb (by omega) (by omega)
          else
            if h_51241500 : b < 51241500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s03 b hb (by omega) (by omega)
            else
              if h_51242000 : b < 51242000 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s04 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s05 b hb (by omega) (by omega)
        else
          if h_51243500 : b < 51243500 then
            if h_51243000 : b < 51243000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s06 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s07 b hb (by omega) (by omega)
          else
            if h_51244000 : b < 51244000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s08 b hb (by omega) (by omega)
            else
              if h_51244500 : b < 51244500 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s09 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s10 b hb (by omega) (by omega)
      else
        if h_51247500 : b < 51247500 then
          if h_51246000 : b < 51246000 then
            if h_51245500 : b < 51245500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s11 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s12 b hb (by omega) (by omega)
          else
            if h_51246500 : b < 51246500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s13 b hb (by omega) (by omega)
            else
              if h_51247000 : b < 51247000 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s14 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s15 b hb (by omega) (by omega)
        else
          if h_51248500 : b < 51248500 then
            if h_51248000 : b < 51248000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s16 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s17 b hb (by omega) (by omega)
          else
            if h_51249000 : b < 51249000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s18 b hb (by omega) (by omega)
            else
              if h_51249500 : b < 51249500 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s19 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s20 b hb (by omega) (by omega)
    else
      if h_51255000 : b < 51255000 then
        if h_51252500 : b < 51252500 then
          if h_51251000 : b < 51251000 then
            if h_51250500 : b < 51250500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s21 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s22 b hb (by omega) (by omega)
          else
            if h_51251500 : b < 51251500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s23 b hb (by omega) (by omega)
            else
              if h_51252000 : b < 51252000 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s24 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s25 b hb (by omega) (by omega)
        else
          if h_51253500 : b < 51253500 then
            if h_51253000 : b < 51253000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s26 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s27 b hb (by omega) (by omega)
          else
            if h_51254000 : b < 51254000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s28 b hb (by omega) (by omega)
            else
              if h_51254500 : b < 51254500 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s29 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s30 b hb (by omega) (by omega)
      else
        if h_51257500 : b < 51257500 then
          if h_51256000 : b < 51256000 then
            if h_51255500 : b < 51255500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s31 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s32 b hb (by omega) (by omega)
          else
            if h_51256500 : b < 51256500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s33 b hb (by omega) (by omega)
            else
              if h_51257000 : b < 51257000 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s34 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s35 b hb (by omega) (by omega)
        else
          if h_51258500 : b < 51258500 then
            if h_51258000 : b < 51258000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s36 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s37 b hb (by omega) (by omega)
          else
            if h_51259000 : b < 51259000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s38 b hb (by omega) (by omega)
            else
              if h_51259500 : b < 51259500 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s39 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s40 b hb (by omega) (by omega)
  else
    if h_51270000 : b < 51270000 then
      if h_51265000 : b < 51265000 then
        if h_51262500 : b < 51262500 then
          if h_51261000 : b < 51261000 then
            if h_51260500 : b < 51260500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s41 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s42 b hb (by omega) (by omega)
          else
            if h_51261500 : b < 51261500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s43 b hb (by omega) (by omega)
            else
              if h_51262000 : b < 51262000 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s44 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s45 b hb (by omega) (by omega)
        else
          if h_51263500 : b < 51263500 then
            if h_51263000 : b < 51263000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s46 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s47 b hb (by omega) (by omega)
          else
            if h_51264000 : b < 51264000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s48 b hb (by omega) (by omega)
            else
              if h_51264500 : b < 51264500 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s49 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s50 b hb (by omega) (by omega)
      else
        if h_51267500 : b < 51267500 then
          if h_51266000 : b < 51266000 then
            if h_51265500 : b < 51265500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s51 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s52 b hb (by omega) (by omega)
          else
            if h_51266500 : b < 51266500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s53 b hb (by omega) (by omega)
            else
              if h_51267000 : b < 51267000 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s54 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s55 b hb (by omega) (by omega)
        else
          if h_51268500 : b < 51268500 then
            if h_51268000 : b < 51268000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s56 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s57 b hb (by omega) (by omega)
          else
            if h_51269000 : b < 51269000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s58 b hb (by omega) (by omega)
            else
              if h_51269500 : b < 51269500 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s59 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s60 b hb (by omega) (by omega)
    else
      if h_51275000 : b < 51275000 then
        if h_51272500 : b < 51272500 then
          if h_51271000 : b < 51271000 then
            if h_51270500 : b < 51270500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s61 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s62 b hb (by omega) (by omega)
          else
            if h_51271500 : b < 51271500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s63 b hb (by omega) (by omega)
            else
              if h_51272000 : b < 51272000 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s64 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s65 b hb (by omega) (by omega)
        else
          if h_51273500 : b < 51273500 then
            if h_51273000 : b < 51273000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s66 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s67 b hb (by omega) (by omega)
          else
            if h_51274000 : b < 51274000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s68 b hb (by omega) (by omega)
            else
              if h_51274500 : b < 51274500 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s69 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s70 b hb (by omega) (by omega)
      else
        if h_51277500 : b < 51277500 then
          if h_51276000 : b < 51276000 then
            if h_51275500 : b < 51275500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s71 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s72 b hb (by omega) (by omega)
          else
            if h_51276500 : b < 51276500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s73 b hb (by omega) (by omega)
            else
              if h_51277000 : b < 51277000 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s74 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s75 b hb (by omega) (by omega)
        else
          if h_51278500 : b < 51278500 then
            if h_51278000 : b < 51278000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s76 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s77 b hb (by omega) (by omega)
          else
            if h_51279000 : b < 51279000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s78 b hb (by omega) (by omega)
            else
              if h_51279500 : b < 51279500 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s79 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s80 b hb (by omega) (by omega)
