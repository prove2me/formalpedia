-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp156
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:15:01.435478+00:00
-- url     : https://prove2.me/submissions/42f87427-f8c4-4a72-bc85-f7df6e4ac0a4

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_3d.hex_30.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07738
import Theorems.hex_59.hex_87.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07739
import Theorems.hex_c6.hex_db.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07740
import Theorems.hex_13.hex_18.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07741
import Theorems.hex_42.hex_64.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07742
import Theorems.hex_9c.hex_87.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07743
import Theorems.hex_d0.hex_7f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07744
import Theorems.hex_ae.hex_17.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07745
import Theorems.hex_a1.hex_ba.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07746
import Theorems.hex_57.hex_54.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07747
import Theorems.hex_37.hex_07.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07748
import Theorems.hex_08.hex_16.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07749
import Theorems.hex_a5.hex_b9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07750
import Theorems.hex_84.hex_a3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07751
import Theorems.hex_a8.hex_80.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07752
import Theorems.hex_9e.hex_d0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07753
import Theorems.hex_7b.hex_f7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07754
import Theorems.hex_0c.hex_81.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07755
import Theorems.hex_f3.hex_c9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07756
import Theorems.hex_8e.hex_17.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07757
import Theorems.hex_af.hex_41.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07758
import Theorems.hex_b6.hex_99.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07759
import Theorems.hex_82.hex_cd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07760
import Theorems.hex_25.hex_d8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07761
import Theorems.hex_77.hex_06.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07762
import Theorems.hex_9d.hex_6b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07763
import Theorems.hex_83.hex_ff.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07764
import Theorems.hex_54.hex_51.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07765
import Theorems.hex_36.hex_c1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07766
import Theorems.hex_59.hex_1c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07767
import Theorems.hex_4a.hex_8a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07768
import Theorems.hex_a4.hex_6b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07769
import Theorems.hex_79.hex_35.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07770
import Theorems.hex_2f.hex_24.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07771
import Theorems.hex_2e.hex_2b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07772
import Theorems.hex_99.hex_5e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07773
import Theorems.hex_ab.hex_06.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07774
import Theorems.hex_1c.hex_61.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07775
import Theorems.hex_79.hex_13.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07776
import Theorems.hex_21.hex_c1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07777
import Theorems.hex_5a.hex_49.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07778
import Theorems.hex_25.hex_90.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07779
import Theorems.hex_99.hex_e0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07780
import Theorems.hex_00.hex_f7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07781
import Theorems.hex_b0.hex_47.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07782
import Theorems.hex_36.hex_63.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07783
import Theorems.hex_83.hex_d3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07784
import Theorems.hex_2e.hex_c0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07785
import Theorems.hex_62.hex_16.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07786

theorem solution (n : Nat)
    (hn : 7138238304410545217 < n) (hupper : n <= 8198927391296255473) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_7639414894591921261 : n ≤ 7639414894591921261 then
    if h_7384575971553946219 : n ≤ 7384575971553946219 then
      if h_7260362750774603287 : n ≤ 7260362750774603287 then
        if h_7199041555224444637 : n ≤ 7199041555224444637 then
          if h_7158448790898264383 : n ≤ 7158448790898264383 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07738 n (by omega) (by omega)
          else
            if h_7178716495544331571 : n ≤ 7178716495544331571 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07739 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07740 n (by omega) (by omega)
        else
          if h_7219424107895158591 : n ≤ 7219424107895158591 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07741 n (by omega) (by omega)
          else
            if h_7239864517672070759 : n ≤ 7239864517672070759 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07742 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07743 n (by omega) (by omega)
      else
        if h_7322205897532738309 : n ≤ 7322205897532738309 then
          if h_7280918628723599677 : n ≤ 7280918628723599677 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07744 n (by omega) (by omega)
          else
            if h_7301533115377822619 : n ≤ 7301533115377822619 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07745 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07746 n (by omega) (by omega)
        else
          if h_7342937271885250591 : n ≤ 7342937271885250591 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07747 n (by omega) (by omega)
          else
            if h_7363727135967060121 : n ≤ 7363727135967060121 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07748 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07749 n (by omega) (by omega)
    else
      if h_7510914413387407391 : n ≤ 7510914413387407391 then
        if h_7447477425112927649 : n ≤ 7447477425112927649 then
          if h_7405483909273856047 : n ≤ 7405483909273856047 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07750 n (by omega) (by omega)
          else
            if h_7426450884061845721 : n ≤ 7426450884061845721 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07751 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07752 n (by omega) (by omega)
        else
          if h_7468563297784133873 : n ≤ 7468563297784133873 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07753 n (by omega) (by omega)
          else
            if h_7489708825289056523 : n ≤ 7489708825289056523 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07754 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07755 n (by omega) (by omega)
      else
        if h_7574892110612523847 : n ≤ 7574892110612523847 then
          if h_7532180107786813511 : n ≤ 7532180107786813511 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07756 n (by omega) (by omega)
          else
            if h_7553506013757763883 : n ≤ 7553506013757763883 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07757 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07758 n (by omega) (by omega)
        else
          if h_7596338939367781973 : n ≤ 7596338939367781973 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07759 n (by omega) (by omega)
          else
            if h_7617846513134661227 : n ≤ 7617846513134661227 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07760 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07761 n (by omega) (by omega)
  else
    if h_7903047985073758579 : n ≤ 7903047985073758579 then
      if h_7770113224424102369 : n ≤ 7770113224424102369 then
        if h_7704486840280639477 : n ≤ 7704486840280639477 then
          if h_7661044107201706409 : n ≤ 7661044107201706409 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07762 n (by omega) (by omega)
          else
            if h_7682734767678175787 : n ≤ 7682734767678175787 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07763 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07764 n (by omega) (by omega)
        else
          if h_7726300594212059999 : n ≤ 7726300594212059999 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07765 n (by omega) (by omega)
          else
            if h_7748175759388131211 : n ≤ 7748175759388131211 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07766 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07767 n (by omega) (by omega)
      else
        if h_7836298679467036721 : n ≤ 7836298679467036721 then
          if h_7792112747232812389 : n ≤ 7792112747232812389 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07768 n (by omega) (by omega)
          else
            if h_7814174471561331233 : n ≤ 7814174471561331233 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07769 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07770 n (by omega) (by omega)
        else
          if h_7858485554889704341 : n ≤ 7858485554889704341 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07771 n (by omega) (by omega)
          else
            if h_7880735252661834757 : n ≤ 7880735252661834757 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07772 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07773 n (by omega) (by omega)
    else
      if h_8038257094650947309 : n ≤ 8038257094650947309 then
        if h_7970365830950305873 : n ≤ 7970365830950305873 then
          if h_7925423851677105253 : n ≤ 7925423851677105253 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07774 n (by omega) (by omega)
          else
            if h_7947863049779226527 : n ≤ 7947863049779226527 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07775 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07776 n (by omega) (by omega)
        else
          if h_7992932353267025323 : n ≤ 7992932353267025323 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07777 n (by omega) (by omega)
          else
            if h_8015562700914146239 : n ≤ 8015562700914146239 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07778 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07779 n (by omega) (by omega)
      else
        if h_8106726268993120931 : n ≤ 8106726268993120931 then
          if h_8061015408578786561 : n ≤ 8061015408578786561 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07780 n (by omega) (by omega)
          else
            if h_8083838466258539059 : n ≤ 8083838466258539059 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07781 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07782 n (by omega) (by omega)
        else
          if h_8152696499335122473 : n ≤ 8152696499335122473 then
            if h_8129678902405131419 : n ≤ 8129678902405131419 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07783 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07784 n (by omega) (by omega)
          else
            if h_8175779282626402957 : n ≤ 8175779282626402957 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07785 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07786 n (by omega) (by omega)
