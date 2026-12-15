-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp061
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:14:07.258929+00:00
-- url     : https://prove2.me/submissions/6656fbb9-0d80-4f3f-a031-3c209cac2278

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_84.hex_94.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03001
import Theorems.hex_c8.hex_d8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03002
import Theorems.hex_f1.hex_ea.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03003
import Theorems.hex_8c.hex_6c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03004
import Theorems.hex_49.hex_6d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03005
import Theorems.hex_8c.hex_fc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03006
import Theorems.hex_7d.hex_31.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03007
import Theorems.hex_a8.hex_17.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03008
import Theorems.hex_60.hex_28.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03009
import Theorems.hex_c0.hex_fa.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03010
import Theorems.hex_2f.hex_18.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03011
import Theorems.hex_5a.hex_98.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03012
import Theorems.hex_7d.hex_9b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03013
import Theorems.hex_16.hex_5a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03014
import Theorems.hex_8b.hex_49.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03015
import Theorems.hex_9b.hex_cf.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03016
import Theorems.hex_92.hex_4a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03017
import Theorems.hex_97.hex_98.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03018
import Theorems.hex_ae.hex_3d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03019
import Theorems.hex_bf.hex_f4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03020
import Theorems.hex_45.hex_17.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03021
import Theorems.hex_20.hex_f1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03022
import Theorems.hex_22.hex_77.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03023
import Theorems.hex_e2.hex_75.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03024
import Theorems.hex_39.hex_48.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03025
import Theorems.hex_7f.hex_50.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03026
import Theorems.hex_1d.hex_cc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03027
import Theorems.hex_e8.hex_2d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03028
import Theorems.hex_37.hex_76.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03029
import Theorems.hex_ce.hex_02.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03030
import Theorems.hex_d5.hex_ea.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03031
import Theorems.hex_92.hex_42.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03032
import Theorems.hex_55.hex_40.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03033
import Theorems.hex_0a.hex_7a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03034
import Theorems.hex_c4.hex_5f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03035
import Theorems.hex_c7.hex_f1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03036
import Theorems.hex_0b.hex_c0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03037
import Theorems.hex_11.hex_1b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03038
import Theorems.hex_5a.hex_0c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03039
import Theorems.hex_30.hex_8b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03040
import Theorems.hex_3b.hex_50.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03041
import Theorems.hex_9a.hex_8c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03042
import Theorems.hex_b6.hex_ed.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03043
import Theorems.hex_4e.hex_65.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03044
import Theorems.hex_4a.hex_0a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03045
import Theorems.hex_21.hex_45.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03046
import Theorems.hex_5b.hex_3d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03047
import Theorems.hex_69.hex_cc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03048
import Theorems.hex_8c.hex_da.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03049
import Theorems.hex_1f.hex_06.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03050

theorem solution (n : Nat)
    (hn : 15174303375743 < n) (hupper : n <= 17170407053213) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_16141529224361 : n ≤ 16141529224361 then
    if h_15631116551527 : n ≤ 15631116551527 then
      if h_15401016351211 : n ≤ 15401016351211 then
        if h_15287239594247 : n ≤ 15287239594247 then
          if h_15211855773019 : n ≤ 15211855773019 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03001 n (by omega) (by omega)
          else
            if h_15249501102571 : n ≤ 15249501102571 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03002 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03003 n (by omega) (by omega)
        else
          if h_15325071478627 : n ≤ 15325071478627 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03004 n (by omega) (by omega)
          else
            if h_15362996987077 : n ≤ 15362996987077 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03005 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03006 n (by omega) (by omega)
      else
        if h_15515639902877 : n ≤ 15515639902877 then
          if h_15439129803217 : n ≤ 15439129803217 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03007 n (by omega) (by omega)
          else
            if h_15477337575961 : n ≤ 15477337575961 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03008 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03009 n (by omega) (by omega)
        else
          if h_15554037017993 : n ≤ 15554037017993 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03010 n (by omega) (by omega)
          else
            if h_15592529155831 : n ≤ 15592529155831 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03011 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03012 n (by omega) (by omega)
    else
      if h_15864654583343 : n ≤ 15864654583343 then
        if h_15747452646227 : n ≤ 15747452646227 then
          if h_15669799440871 : n ≤ 15669799440871 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03013 n (by omega) (by omega)
          else
            if h_15708578060141 : n ≤ 15708578060141 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03014 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03015 n (by omega) (by omega)
        else
          if h_15786423436499 : n ≤ 15786423436499 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03016 n (by omega) (by omega)
          else
            if h_15825490669343 : n ≤ 15825490669343 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03017 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03018 n (by omega) (by omega)
      else
        if h_15982728807433 : n ≤ 15982728807433 then
          if h_15903915417617 : n ≤ 15903915417617 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03019 n (by omega) (by omega)
          else
            if h_15943273412203 : n ≤ 15943273412203 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03020 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03021 n (by omega) (by omega)
        else
          if h_16061932764541 : n ≤ 16061932764541 then
            if h_16022281844297 : n ≤ 16022281844297 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03022 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03023 n (by omega) (by omega)
          else
            if h_16101681810251 : n ≤ 16101681810251 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03024 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03025 n (by omega) (by omega)
  else
    if h_16627460146529 : n ≤ 16627460146529 then
      if h_16382693120533 : n ≤ 16382693120533 then
        if h_16261664114671 : n ≤ 16261664114671 then
          if h_16181475250379 : n ≤ 16181475250379 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03026 n (by omega) (by omega)
          else
            if h_16221520132241 : n ≤ 16221520132241 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03027 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03028 n (by omega) (by omega)
        else
          if h_16301907442901 : n ≤ 16301907442901 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03029 n (by omega) (by omega)
          else
            if h_16342250362657 : n ≤ 16342250362657 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03030 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03031 n (by omega) (by omega)
      else
        if h_16504622896453 : n ≤ 16504622896453 then
          if h_16423235963593 : n ≤ 16423235963593 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03032 n (by omega) (by omega)
          else
            if h_16463879139439 : n ≤ 16463879139439 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03033 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03034 n (by omega) (by omega)
        else
          if h_16545467483549 : n ≤ 16545467483549 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03035 n (by omega) (by omega)
          else
            if h_16586413150193 : n ≤ 16586413150193 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03036 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03037 n (by omega) (by omega)
    else
      if h_16875884135233 : n ≤ 16875884135233 then
        if h_16751211624709 : n ≤ 16751211624709 then
          if h_16668608723387 : n ≤ 16668608723387 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03038 n (by omega) (by omega)
          else
            if h_16709859132079 : n ≤ 16709859132079 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03039 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03040 n (by omega) (by omega)
        else
          if h_16792666453859 : n ≤ 16792666453859 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03041 n (by omega) (by omega)
          else
            if h_16834223872727 : n ≤ 16834223872727 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03042 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03043 n (by omega) (by omega)
      else
        if h_17001484532699 : n ≤ 17001484532699 then
          if h_16917647495813 : n ≤ 16917647495813 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03044 n (by omega) (by omega)
          else
            if h_16959514209611 : n ≤ 16959514209611 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03045 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03046 n (by omega) (by omega)
        else
          if h_17085737032213 : n ≤ 17085737032213 then
            if h_17043558721139 : n ≤ 17043558721139 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03047 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03048 n (by omega) (by omega)
          else
            if h_17128019723447 : n ≤ 17128019723447 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03049 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03050 n (by omega) (by omega)
