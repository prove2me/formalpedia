-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:08:20.643051+00:00
-- url     : https://prove2.me/submissions/37f4c0c9-a56e-4567-a124-e474c32962cc

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_d5.hex_c9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s01
import Theorems.hex_62.hex_d1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s02
import Theorems.hex_f8.hex_f8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s03
import Theorems.hex_46.hex_4c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s04
import Theorems.hex_65.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s05
import Theorems.hex_88.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s06
import Theorems.hex_23.hex_38.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s07
import Theorems.hex_66.hex_fc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s08
import Theorems.hex_de.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s09
import Theorems.hex_f4.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s10
import Theorems.hex_6d.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s11
import Theorems.hex_24.hex_a6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s12
import Theorems.hex_40.hex_17.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s13
import Theorems.hex_1d.hex_eb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s14
import Theorems.hex_3b.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s15
import Theorems.hex_38.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s16
import Theorems.hex_df.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s17
import Theorems.hex_d6.hex_bf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s18
import Theorems.hex_06.hex_f9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s19
import Theorems.hex_b1.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s20
import Theorems.hex_e2.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s21
import Theorems.hex_f0.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s22
import Theorems.hex_b7.hex_30.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s23
import Theorems.hex_61.hex_a7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s24
import Theorems.hex_48.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s25
import Theorems.hex_d1.hex_f7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s26
import Theorems.hex_6b.hex_78.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s27
import Theorems.hex_dc.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s28
import Theorems.hex_1a.hex_99.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s29
import Theorems.hex_5e.hex_4d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s30
import Theorems.hex_0d.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s31
import Theorems.hex_ad.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s32
import Theorems.hex_c2.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s33
import Theorems.hex_86.hex_2b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s34
import Theorems.hex_3f.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s35
import Theorems.hex_31.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s36
import Theorems.hex_87.hex_00.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s37
import Theorems.hex_3d.hex_ad.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s38
import Theorems.hex_28.hex_5b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s39
import Theorems.hex_7f.hex_5f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s40
import Theorems.hex_0e.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s41
import Theorems.hex_01.hex_d0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s42
import Theorems.hex_3f.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s43
import Theorems.hex_e4.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s44
import Theorems.hex_42.hex_8e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s45
import Theorems.hex_69.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s46
import Theorems.hex_f8.hex_7c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s47
import Theorems.hex_ff.hex_78.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s48
import Theorems.hex_d0.hex_2e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s49
import Theorems.hex_5b.hex_9d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s50
import Theorems.hex_e9.hex_6b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s51
import Theorems.hex_dd.hex_5f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s52
import Theorems.hex_80.hex_0e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s53
import Theorems.hex_b2.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s54
import Theorems.hex_eb.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s55
import Theorems.hex_26.hex_f6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s56
import Theorems.hex_64.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s57
import Theorems.hex_73.hex_ad.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s58
import Theorems.hex_a9.hex_ca.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s59
import Theorems.hex_92.hex_26.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s60
import Theorems.hex_e9.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s61
import Theorems.hex_cf.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s62
import Theorems.hex_ca.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s63
import Theorems.hex_01.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s64
import Theorems.hex_3e.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s65
import Theorems.hex_55.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s66
import Theorems.hex_8d.hex_42.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s67
import Theorems.hex_15.hex_6b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s68
import Theorems.hex_b7.hex_18.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s69
import Theorems.hex_34.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s70
import Theorems.hex_07.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s71
import Theorems.hex_61.hex_67.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s72
import Theorems.hex_28.hex_eb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s73
import Theorems.hex_18.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s74
import Theorems.hex_3c.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s75
import Theorems.hex_29.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s76
import Theorems.hex_ec.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s77
import Theorems.hex_b0.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s78
import Theorems.hex_51.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s79
import Theorems.hex_72.hex_05.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s80

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51440000 <= b) (hhi : b < 51480000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51460000 : b < 51460000 then
    if h_51450000 : b < 51450000 then
      if h_51445000 : b < 51445000 then
        if h_51442500 : b < 51442500 then
          if h_51441000 : b < 51441000 then
            if h_51440500 : b < 51440500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s01 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s02 b hb (by omega) (by omega)
          else
            if h_51441500 : b < 51441500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s03 b hb (by omega) (by omega)
            else
              if h_51442000 : b < 51442000 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s04 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s05 b hb (by omega) (by omega)
        else
          if h_51443500 : b < 51443500 then
            if h_51443000 : b < 51443000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s06 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s07 b hb (by omega) (by omega)
          else
            if h_51444000 : b < 51444000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s08 b hb (by omega) (by omega)
            else
              if h_51444500 : b < 51444500 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s09 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s10 b hb (by omega) (by omega)
      else
        if h_51447500 : b < 51447500 then
          if h_51446000 : b < 51446000 then
            if h_51445500 : b < 51445500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s11 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s12 b hb (by omega) (by omega)
          else
            if h_51446500 : b < 51446500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s13 b hb (by omega) (by omega)
            else
              if h_51447000 : b < 51447000 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s14 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s15 b hb (by omega) (by omega)
        else
          if h_51448500 : b < 51448500 then
            if h_51448000 : b < 51448000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s16 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s17 b hb (by omega) (by omega)
          else
            if h_51449000 : b < 51449000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s18 b hb (by omega) (by omega)
            else
              if h_51449500 : b < 51449500 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s19 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s20 b hb (by omega) (by omega)
    else
      if h_51455000 : b < 51455000 then
        if h_51452500 : b < 51452500 then
          if h_51451000 : b < 51451000 then
            if h_51450500 : b < 51450500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s21 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s22 b hb (by omega) (by omega)
          else
            if h_51451500 : b < 51451500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s23 b hb (by omega) (by omega)
            else
              if h_51452000 : b < 51452000 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s24 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s25 b hb (by omega) (by omega)
        else
          if h_51453500 : b < 51453500 then
            if h_51453000 : b < 51453000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s26 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s27 b hb (by omega) (by omega)
          else
            if h_51454000 : b < 51454000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s28 b hb (by omega) (by omega)
            else
              if h_51454500 : b < 51454500 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s29 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s30 b hb (by omega) (by omega)
      else
        if h_51457500 : b < 51457500 then
          if h_51456000 : b < 51456000 then
            if h_51455500 : b < 51455500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s31 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s32 b hb (by omega) (by omega)
          else
            if h_51456500 : b < 51456500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s33 b hb (by omega) (by omega)
            else
              if h_51457000 : b < 51457000 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s34 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s35 b hb (by omega) (by omega)
        else
          if h_51458500 : b < 51458500 then
            if h_51458000 : b < 51458000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s36 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s37 b hb (by omega) (by omega)
          else
            if h_51459000 : b < 51459000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s38 b hb (by omega) (by omega)
            else
              if h_51459500 : b < 51459500 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s39 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s40 b hb (by omega) (by omega)
  else
    if h_51470000 : b < 51470000 then
      if h_51465000 : b < 51465000 then
        if h_51462500 : b < 51462500 then
          if h_51461000 : b < 51461000 then
            if h_51460500 : b < 51460500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s41 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s42 b hb (by omega) (by omega)
          else
            if h_51461500 : b < 51461500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s43 b hb (by omega) (by omega)
            else
              if h_51462000 : b < 51462000 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s44 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s45 b hb (by omega) (by omega)
        else
          if h_51463500 : b < 51463500 then
            if h_51463000 : b < 51463000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s46 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s47 b hb (by omega) (by omega)
          else
            if h_51464000 : b < 51464000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s48 b hb (by omega) (by omega)
            else
              if h_51464500 : b < 51464500 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s49 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s50 b hb (by omega) (by omega)
      else
        if h_51467500 : b < 51467500 then
          if h_51466000 : b < 51466000 then
            if h_51465500 : b < 51465500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s51 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s52 b hb (by omega) (by omega)
          else
            if h_51466500 : b < 51466500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s53 b hb (by omega) (by omega)
            else
              if h_51467000 : b < 51467000 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s54 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s55 b hb (by omega) (by omega)
        else
          if h_51468500 : b < 51468500 then
            if h_51468000 : b < 51468000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s56 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s57 b hb (by omega) (by omega)
          else
            if h_51469000 : b < 51469000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s58 b hb (by omega) (by omega)
            else
              if h_51469500 : b < 51469500 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s59 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s60 b hb (by omega) (by omega)
    else
      if h_51475000 : b < 51475000 then
        if h_51472500 : b < 51472500 then
          if h_51471000 : b < 51471000 then
            if h_51470500 : b < 51470500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s61 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s62 b hb (by omega) (by omega)
          else
            if h_51471500 : b < 51471500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s63 b hb (by omega) (by omega)
            else
              if h_51472000 : b < 51472000 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s64 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s65 b hb (by omega) (by omega)
        else
          if h_51473500 : b < 51473500 then
            if h_51473000 : b < 51473000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s66 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s67 b hb (by omega) (by omega)
          else
            if h_51474000 : b < 51474000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s68 b hb (by omega) (by omega)
            else
              if h_51474500 : b < 51474500 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s69 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s70 b hb (by omega) (by omega)
      else
        if h_51477500 : b < 51477500 then
          if h_51476000 : b < 51476000 then
            if h_51475500 : b < 51475500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s71 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s72 b hb (by omega) (by omega)
          else
            if h_51476500 : b < 51476500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s73 b hb (by omega) (by omega)
            else
              if h_51477000 : b < 51477000 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s74 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s75 b hb (by omega) (by omega)
        else
          if h_51478500 : b < 51478500 then
            if h_51478000 : b < 51478000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s76 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s77 b hb (by omega) (by omega)
          else
            if h_51479000 : b < 51479000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s78 b hb (by omega) (by omega)
            else
              if h_51479500 : b < 51479500 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s79 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s80 b hb (by omega) (by omega)
