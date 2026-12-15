-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:07:59.526212+00:00
-- url     : https://prove2.me/submissions/cae9cdaa-4190-48ff-bc88-28ae84047da4

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_29.hex_d0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s01
import Theorems.hex_4e.hex_0e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s02
import Theorems.hex_fe.hex_98.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s03
import Theorems.hex_62.hex_c0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s04
import Theorems.hex_44.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s05
import Theorems.hex_1f.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s06
import Theorems.hex_17.hex_39.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s07
import Theorems.hex_8f.hex_95.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s08
import Theorems.hex_be.hex_8e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s09
import Theorems.hex_79.hex_02.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s10
import Theorems.hex_7e.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s11
import Theorems.hex_ab.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s12
import Theorems.hex_d8.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s13
import Theorems.hex_0f.hex_ec.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s14
import Theorems.hex_f9.hex_18.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s15
import Theorems.hex_b1.hex_5b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s16
import Theorems.hex_78.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s17
import Theorems.hex_44.hex_42.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s18
import Theorems.hex_9b.hex_c2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s19
import Theorems.hex_74.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s20
import Theorems.hex_19.hex_99.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s21
import Theorems.hex_f6.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s22
import Theorems.hex_f6.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s23
import Theorems.hex_87.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s24
import Theorems.hex_90.hex_6b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s25
import Theorems.hex_7e.hex_98.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s26
import Theorems.hex_34.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s27
import Theorems.hex_9b.hex_63.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s28
import Theorems.hex_7b.hex_08.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s29
import Theorems.hex_17.hex_c6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s30
import Theorems.hex_53.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s31
import Theorems.hex_8b.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s32
import Theorems.hex_84.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s33
import Theorems.hex_33.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s34
import Theorems.hex_eb.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s35
import Theorems.hex_18.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s36
import Theorems.hex_75.hex_33.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s37
import Theorems.hex_12.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s38
import Theorems.hex_66.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s39
import Theorems.hex_1f.hex_6b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s40
import Theorems.hex_6b.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s41
import Theorems.hex_65.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s42
import Theorems.hex_cc.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s43
import Theorems.hex_8e.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s44
import Theorems.hex_b0.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s45
import Theorems.hex_3d.hex_ab.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s46
import Theorems.hex_33.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s47
import Theorems.hex_bf.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s48
import Theorems.hex_9b.hex_7b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s49
import Theorems.hex_3a.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s50
import Theorems.hex_6e.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s51
import Theorems.hex_7a.hex_7e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s52
import Theorems.hex_ae.hex_7e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s53
import Theorems.hex_6f.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s54
import Theorems.hex_3c.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s55
import Theorems.hex_c0.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s56
import Theorems.hex_38.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s57
import Theorems.hex_72.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s58
import Theorems.hex_28.hex_2e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s59
import Theorems.hex_c8.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s60
import Theorems.hex_96.hex_33.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s61
import Theorems.hex_58.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s62
import Theorems.hex_ae.hex_c3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s63
import Theorems.hex_9b.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s64
import Theorems.hex_b7.hex_99.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s65
import Theorems.hex_ad.hex_2e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s66
import Theorems.hex_48.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s67
import Theorems.hex_5a.hex_f6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s68
import Theorems.hex_db.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s69
import Theorems.hex_ca.hex_67.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s70
import Theorems.hex_ef.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s71
import Theorems.hex_e3.hex_41.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s72
import Theorems.hex_df.hex_57.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s73
import Theorems.hex_57.hex_c4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s74
import Theorems.hex_09.hex_ae.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s75
import Theorems.hex_5a.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s76
import Theorems.hex_6b.hex_cd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s77
import Theorems.hex_82.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s78
import Theorems.hex_2c.hex_ee.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s79
import Theorems.hex_08.hex_cd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s80

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51200000 <= b) (hhi : b < 51240000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51220000 : b < 51220000 then
    if h_51210000 : b < 51210000 then
      if h_51205000 : b < 51205000 then
        if h_51202500 : b < 51202500 then
          if h_51201000 : b < 51201000 then
            if h_51200500 : b < 51200500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s01 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s02 b hb (by omega) (by omega)
          else
            if h_51201500 : b < 51201500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s03 b hb (by omega) (by omega)
            else
              if h_51202000 : b < 51202000 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s04 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s05 b hb (by omega) (by omega)
        else
          if h_51203500 : b < 51203500 then
            if h_51203000 : b < 51203000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s06 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s07 b hb (by omega) (by omega)
          else
            if h_51204000 : b < 51204000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s08 b hb (by omega) (by omega)
            else
              if h_51204500 : b < 51204500 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s09 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s10 b hb (by omega) (by omega)
      else
        if h_51207500 : b < 51207500 then
          if h_51206000 : b < 51206000 then
            if h_51205500 : b < 51205500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s11 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s12 b hb (by omega) (by omega)
          else
            if h_51206500 : b < 51206500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s13 b hb (by omega) (by omega)
            else
              if h_51207000 : b < 51207000 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s14 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s15 b hb (by omega) (by omega)
        else
          if h_51208500 : b < 51208500 then
            if h_51208000 : b < 51208000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s16 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s17 b hb (by omega) (by omega)
          else
            if h_51209000 : b < 51209000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s18 b hb (by omega) (by omega)
            else
              if h_51209500 : b < 51209500 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s19 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s20 b hb (by omega) (by omega)
    else
      if h_51215000 : b < 51215000 then
        if h_51212500 : b < 51212500 then
          if h_51211000 : b < 51211000 then
            if h_51210500 : b < 51210500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s21 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s22 b hb (by omega) (by omega)
          else
            if h_51211500 : b < 51211500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s23 b hb (by omega) (by omega)
            else
              if h_51212000 : b < 51212000 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s24 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s25 b hb (by omega) (by omega)
        else
          if h_51213500 : b < 51213500 then
            if h_51213000 : b < 51213000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s26 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s27 b hb (by omega) (by omega)
          else
            if h_51214000 : b < 51214000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s28 b hb (by omega) (by omega)
            else
              if h_51214500 : b < 51214500 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s29 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s30 b hb (by omega) (by omega)
      else
        if h_51217500 : b < 51217500 then
          if h_51216000 : b < 51216000 then
            if h_51215500 : b < 51215500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s31 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s32 b hb (by omega) (by omega)
          else
            if h_51216500 : b < 51216500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s33 b hb (by omega) (by omega)
            else
              if h_51217000 : b < 51217000 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s34 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s35 b hb (by omega) (by omega)
        else
          if h_51218500 : b < 51218500 then
            if h_51218000 : b < 51218000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s36 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s37 b hb (by omega) (by omega)
          else
            if h_51219000 : b < 51219000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s38 b hb (by omega) (by omega)
            else
              if h_51219500 : b < 51219500 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s39 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s40 b hb (by omega) (by omega)
  else
    if h_51230000 : b < 51230000 then
      if h_51225000 : b < 51225000 then
        if h_51222500 : b < 51222500 then
          if h_51221000 : b < 51221000 then
            if h_51220500 : b < 51220500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s41 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s42 b hb (by omega) (by omega)
          else
            if h_51221500 : b < 51221500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s43 b hb (by omega) (by omega)
            else
              if h_51222000 : b < 51222000 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s44 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s45 b hb (by omega) (by omega)
        else
          if h_51223500 : b < 51223500 then
            if h_51223000 : b < 51223000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s46 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s47 b hb (by omega) (by omega)
          else
            if h_51224000 : b < 51224000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s48 b hb (by omega) (by omega)
            else
              if h_51224500 : b < 51224500 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s49 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s50 b hb (by omega) (by omega)
      else
        if h_51227500 : b < 51227500 then
          if h_51226000 : b < 51226000 then
            if h_51225500 : b < 51225500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s51 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s52 b hb (by omega) (by omega)
          else
            if h_51226500 : b < 51226500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s53 b hb (by omega) (by omega)
            else
              if h_51227000 : b < 51227000 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s54 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s55 b hb (by omega) (by omega)
        else
          if h_51228500 : b < 51228500 then
            if h_51228000 : b < 51228000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s56 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s57 b hb (by omega) (by omega)
          else
            if h_51229000 : b < 51229000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s58 b hb (by omega) (by omega)
            else
              if h_51229500 : b < 51229500 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s59 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s60 b hb (by omega) (by omega)
    else
      if h_51235000 : b < 51235000 then
        if h_51232500 : b < 51232500 then
          if h_51231000 : b < 51231000 then
            if h_51230500 : b < 51230500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s61 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s62 b hb (by omega) (by omega)
          else
            if h_51231500 : b < 51231500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s63 b hb (by omega) (by omega)
            else
              if h_51232000 : b < 51232000 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s64 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s65 b hb (by omega) (by omega)
        else
          if h_51233500 : b < 51233500 then
            if h_51233000 : b < 51233000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s66 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s67 b hb (by omega) (by omega)
          else
            if h_51234000 : b < 51234000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s68 b hb (by omega) (by omega)
            else
              if h_51234500 : b < 51234500 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s69 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s70 b hb (by omega) (by omega)
      else
        if h_51237500 : b < 51237500 then
          if h_51236000 : b < 51236000 then
            if h_51235500 : b < 51235500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s71 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s72 b hb (by omega) (by omega)
          else
            if h_51236500 : b < 51236500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s73 b hb (by omega) (by omega)
            else
              if h_51237000 : b < 51237000 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s74 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s75 b hb (by omega) (by omega)
        else
          if h_51238500 : b < 51238500 then
            if h_51238000 : b < 51238000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s76 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s77 b hb (by omega) (by omega)
          else
            if h_51239000 : b < 51239000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s78 b hb (by omega) (by omega)
            else
              if h_51239500 : b < 51239500 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s79 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s80 b hb (by omega) (by omega)
