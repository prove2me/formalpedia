-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp075
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:13:33.351857+00:00
-- url     : https://prove2.me/submissions/2ac7dddc-63d7-4dd2-a22d-199265c7cbc1

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_d9.hex_6c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03701
import Theorems.hex_4f.hex_09.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03702
import Theorems.hex_0a.hex_14.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03703
import Theorems.hex_17.hex_92.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03704
import Theorems.hex_03.hex_f5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03705
import Theorems.hex_60.hex_fa.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03706
import Theorems.hex_68.hex_a6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03707
import Theorems.hex_b6.hex_59.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03708
import Theorems.hex_9f.hex_38.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03709
import Theorems.hex_b6.hex_a2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03710
import Theorems.hex_06.hex_2f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03711
import Theorems.hex_57.hex_c5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03712
import Theorems.hex_a1.hex_00.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03713
import Theorems.hex_18.hex_87.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03714
import Theorems.hex_d1.hex_dd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03715
import Theorems.hex_94.hex_10.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03716
import Theorems.hex_3f.hex_a8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03717
import Theorems.hex_22.hex_09.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03718
import Theorems.hex_a2.hex_79.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03719
import Theorems.hex_a5.hex_7d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03720
import Theorems.hex_0a.hex_a8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03721
import Theorems.hex_95.hex_6b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03722
import Theorems.hex_2d.hex_5f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03723
import Theorems.hex_6f.hex_95.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03724
import Theorems.hex_b5.hex_36.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03725
import Theorems.hex_b5.hex_87.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03726
import Theorems.hex_80.hex_a8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03727
import Theorems.hex_c4.hex_ed.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03728
import Theorems.hex_2c.hex_8b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03729
import Theorems.hex_4d.hex_07.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03730
import Theorems.hex_0b.hex_bd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03731
import Theorems.hex_93.hex_4b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03732
import Theorems.hex_a7.hex_55.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03733
import Theorems.hex_03.hex_67.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03734
import Theorems.hex_ed.hex_78.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03735
import Theorems.hex_2d.hex_51.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03736
import Theorems.hex_c9.hex_30.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03737
import Theorems.hex_a0.hex_f2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03738
import Theorems.hex_5c.hex_a2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03739
import Theorems.hex_b7.hex_c3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03740
import Theorems.hex_6d.hex_5f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03741
import Theorems.hex_b8.hex_23.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03742
import Theorems.hex_14.hex_34.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03743
import Theorems.hex_98.hex_69.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03744
import Theorems.hex_8c.hex_7d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03745
import Theorems.hex_d6.hex_9c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03746
import Theorems.hex_36.hex_9b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03747
import Theorems.hex_85.hex_31.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03748
import Theorems.hex_27.hex_9a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03749
import Theorems.hex_72.hex_0f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03750

theorem solution (n : Nat)
    (hn : 85608001936621 < n) (hupper : n <= 96869306228069) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_91064744852701 : n ≤ 91064744852701 then
    if h_88185178781671 : n ≤ 88185178781671 then
      if h_86887035603551 : n ≤ 86887035603551 then
        if h_86245147760423 : n ≤ 86245147760423 then
          if h_85819859154719 : n ≤ 85819859154719 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03701 n (by omega) (by omega)
          else
            if h_86032240663507 : n ≤ 86032240663507 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03702 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03703 n (by omega) (by omega)
        else
          if h_86458581746279 : n ≤ 86458581746279 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03704 n (by omega) (by omega)
          else
            if h_86672543924909 : n ≤ 86672543924909 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03705 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03706 n (by omega) (by omega)
      else
        if h_87533700758459 : n ≤ 87533700758459 then
          if h_87102058092359 : n ≤ 87102058092359 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03707 n (by omega) (by omega)
          else
            if h_87317612704877 : n ≤ 87317612704877 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03708 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03709 n (by omega) (by omega)
        else
          if h_87750323573069 : n ≤ 87750323573069 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03710 n (by omega) (by omega)
          else
            if h_87967482471839 : n ≤ 87967482471839 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03711 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03712 n (by omega) (by omega)
    else
      if h_89502716978929 : n ≤ 89502716978929 then
        if h_88841505492721 : n ≤ 88841505492721 then
          if h_88403413832483 : n ≤ 88403413832483 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03713 n (by omega) (by omega)
          else
            if h_88622188957387 : n ≤ 88622188957387 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03714 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03715 n (by omega) (by omega)
        else
          if h_89061364778977 : n ≤ 89061364778977 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03716 n (by omega) (by omega)
          else
            if h_89281768158839 : n ≤ 89281768158839 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03717 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03718 n (by omega) (by omega)
      else
        if h_90168849595523 : n ≤ 90168849595523 then
          if h_89724212589061 : n ≤ 89724212589061 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03719 n (by omega) (by omega)
          else
            if h_89946256342451 : n ≤ 89946256342451 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03720 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03721 n (by omega) (by omega)
        else
          if h_90615690043477 : n ≤ 90615690043477 then
            if h_90391993708097 : n ≤ 90391993708097 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03722 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03723 n (by omega) (by omega)
          else
            if h_90839939968397 : n ≤ 90839939968397 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03724 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03725 n (by omega) (by omega)
  else
    if h_93806193625769 : n ≤ 93806193625769 then
      if h_92425305453301 : n ≤ 92425305453301 then
        if h_91742503012807 : n ≤ 91742503012807 then
          if h_91290106069819 : n ≤ 91290106069819 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03726 n (by omega) (by omega)
          else
            if h_91516024996453 : n ≤ 91516024996453 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03727 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03728 n (by omega) (by omega)
        else
          if h_91969541502361 : n ≤ 91969541502361 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03729 n (by omega) (by omega)
          else
            if h_92197141852411 : n ≤ 92197141852411 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03730 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03731 n (by omega) (by omega)
      else
        if h_93113189717113 : n ≤ 93113189717113 then
          if h_92654033698879 : n ≤ 92654033698879 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03732 n (by omega) (by omega)
          else
            if h_92883327986569 : n ≤ 92883327986569 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03733 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03734 n (by omega) (by omega)
        else
          if h_93343620294493 : n ≤ 93343620294493 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03735 n (by omega) (by omega)
          else
            if h_93574621127069 : n ≤ 93574621127069 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03736 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03737 n (by omega) (by omega)
    else
      if h_95207713075949 : n ≤ 95207713075949 then
        if h_94504355283007 : n ≤ 94504355283007 then
          if h_94038339205219 : n ≤ 94038339205219 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03738 n (by omega) (by omega)
          else
            if h_94271059283689 : n ≤ 94271059283689 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03739 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03740 n (by omega) (by omega)
        else
          if h_94738228628357 : n ≤ 94738228628357 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03741 n (by omega) (by omega)
          else
            if h_94972680748549 : n ≤ 94972680748549 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03742 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03743 n (by omega) (by omega)
      else
        if h_95916305677081 : n ≤ 95916305677081 then
          if h_95443327046311 : n ≤ 95443327046311 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03744 n (by omega) (by omega)
          else
            if h_95679524099041 : n ≤ 95679524099041 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03745 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03746 n (by omega) (by omega)
        else
          if h_96391628199077 : n ≤ 96391628199077 then
            if h_96153673226911 : n ≤ 96153673226911 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03747 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03748 n (by omega) (by omega)
          else
            if h_96630172047049 : n ≤ 96630172047049 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03749 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03750 n (by omega) (by omega)
