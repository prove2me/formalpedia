-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp155
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:15:01.703925+00:00
-- url     : https://prove2.me/submissions/2ea381ac-53fc-46b0-8baa-b5c1f343bb14

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_dc.hex_8b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07689
import Theorems.hex_9c.hex_39.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07690
import Theorems.hex_f2.hex_a5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07691
import Theorems.hex_d3.hex_0f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07692
import Theorems.hex_11.hex_67.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07693
import Theorems.hex_45.hex_20.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07694
import Theorems.hex_8e.hex_26.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07695
import Theorems.hex_63.hex_fe.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07696
import Theorems.hex_d5.hex_0f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07697
import Theorems.hex_98.hex_a0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07698
import Theorems.hex_76.hex_11.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07699
import Theorems.hex_62.hex_60.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07700
import Theorems.hex_1e.hex_26.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07701
import Theorems.hex_40.hex_ff.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07702
import Theorems.hex_0b.hex_4e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07703
import Theorems.hex_1d.hex_0f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07704
import Theorems.hex_e1.hex_da.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07705
import Theorems.hex_b6.hex_d2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07706
import Theorems.hex_8d.hex_bd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07707
import Theorems.hex_3f.hex_b1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07708
import Theorems.hex_06.hex_5e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07709
import Theorems.hex_57.hex_6c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07710
import Theorems.hex_29.hex_e4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07711
import Theorems.hex_a8.hex_c4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07712
import Theorems.hex_89.hex_e6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07713
import Theorems.hex_da.hex_e7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07714
import Theorems.hex_b4.hex_3e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07715
import Theorems.hex_ff.hex_74.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07716
import Theorems.hex_5b.hex_31.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07717
import Theorems.hex_5e.hex_e0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07718
import Theorems.hex_22.hex_0c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07719
import Theorems.hex_d2.hex_5a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07720
import Theorems.hex_c3.hex_68.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07721
import Theorems.hex_7c.hex_5c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07722
import Theorems.hex_be.hex_bf.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07723
import Theorems.hex_21.hex_1d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07724
import Theorems.hex_1f.hex_c6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07725
import Theorems.hex_46.hex_68.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07726
import Theorems.hex_c9.hex_29.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07727
import Theorems.hex_6f.hex_a0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07728
import Theorems.hex_ae.hex_2f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07729
import Theorems.hex_e9.hex_7d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07730
import Theorems.hex_d1.hex_4d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07731
import Theorems.hex_4e.hex_ac.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07732
import Theorems.hex_cc.hex_7a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07733
import Theorems.hex_7b.hex_4d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07734
import Theorems.hex_15.hex_67.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07735
import Theorems.hex_0c.hex_11.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07736
import Theorems.hex_4b.hex_81.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07737

theorem solution (n : Nat)
    (hn : 6214769977508183639 < n) (hupper : n <= 7138238304410545217) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_6651109566590166611 : n ≤ 6651109566590166611 then
    if h_6429238919813887013 : n ≤ 6429238919813887013 then
      if h_6321094965621896981 : n ≤ 6321094965621896981 then
        if h_6267706842752592511 : n ≤ 6267706842752592511 then
          if h_6232365599889626279 : n ≤ 6232365599889626279 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07689 n (by omega) (by omega)
          else
            if h_6250011211334992979 : n ≤ 6250011211334992979 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07690 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07691 n (by omega) (by omega)
        else
          if h_6285452645585742619 : n ≤ 6285452645585742619 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07692 n (by omega) (by omega)
          else
            if h_6303248565644283599 : n ≤ 6303248565644283599 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07693 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07694 n (by omega) (by omega)
      else
        if h_6374937896097164323 : n ≤ 6374937896097164323 then
          if h_6338991877074696239 : n ≤ 6338991877074696239 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07695 n (by omega) (by omega)
          else
            if h_6356939493124121789 : n ≤ 6356939493124121789 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07696 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07697 n (by omega) (by omega)
        else
          if h_6392987052160677517 : n ≤ 6392987052160677517 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07698 n (by omega) (by omega)
          else
            if h_6411087372401035361 : n ≤ 6411087372401035361 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07699 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07700 n (by omega) (by omega)
    else
      if h_6539233707908839127 : n ≤ 6539233707908839127 then
        if h_6484003067109282829 : n ≤ 6484003067109282829 then
          if h_6447442062306708343 : n ≤ 6447442062306708343 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07701 n (by omega) (by omega)
          else
            if h_6465696710823569507 : n ≤ 6465696710823569507 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07702 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07703 n (by omega) (by omega)
        else
          if h_6502361260351893479 : n ≤ 6502361260351893479 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07704 n (by omega) (by omega)
          else
            if h_6520771406712234391 : n ≤ 6520771406712234391 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07705 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07706 n (by omega) (by omega)
      else
        if h_6594934643307452633 : n ≤ 6594934643307452633 then
          if h_6557748161786265629 : n ≤ 6557748161786265629 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07707 n (by omega) (by omega)
          else
            if h_6576315140665191443 : n ≤ 6576315140665191443 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07708 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07709 n (by omega) (by omega)
        else
          if h_6613606615850975777 : n ≤ 6613606615850975777 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07710 n (by omega) (by omega)
          else
            if h_6632331504920248051 : n ≤ 6632331504920248051 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07711 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07712 n (by omega) (by omega)
  else
    if h_6880636784957958961 : n ≤ 6880636784957958961 then
      if h_6764899868416829143 : n ≤ 6764899868416829143 then
        if h_6707763418570995149 : n ≤ 6707763418570995149 then
          if h_6669940707078839167 : n ≤ 6669940707078839167 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07713 n (by omega) (by omega)
          else
            if h_6688825340510632079 : n ≤ 6688825340510632079 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07714 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07715 n (by omega) (by omega)
        else
          if h_6726754966656306773 : n ≤ 6726754966656306773 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07716 n (by omega) (by omega)
          else
            if h_6745800451482742163 : n ≤ 6745800451482742163 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07717 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07718 n (by omega) (by omega)
      else
        if h_6822522917604061069 : n ≤ 6822522917604061069 then
          if h_6784053279248951633 : n ≤ 6784053279248951633 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07719 n (by omega) (by omega)
          else
            if h_6803260835230711769 : n ≤ 6803260835230711769 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07720 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07721 n (by omega) (by omega)
        else
          if h_6841839532187102089 : n ≤ 6841839532187102089 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07722 n (by omega) (by omega)
          else
            if h_6861210805467385483 : n ≤ 6861210805467385483 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07723 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07724 n (by omega) (by omega)
    else
      if h_6998353947777573883 : n ≤ 6998353947777573883 then
        if h_6939245674368331459 : n ≤ 6939245674368331459 then
          if h_6900117712639341731 : n ≤ 6900117712639341731 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07725 n (by omega) (by omega)
          else
            if h_6919654057722733693 : n ≤ 6919654057722733693 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07726 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07727 n (by omega) (by omega)
        else
          if h_6958892732811352117 : n ≤ 6958892732811352117 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07728 n (by omega) (by omega)
          else
            if h_6978595440617484517 : n ≤ 6978595440617484517 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07729 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07730 n (by omega) (by omega)
      else
        if h_7057965591887768431 : n ≤ 7057965591887768431 then
          if h_7018168372092825967 : n ≤ 7018168372092825967 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07731 n (by omega) (by omega)
          else
            if h_7038038758481889797 : n ≤ 7038038758481889797 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07732 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07733 n (by omega) (by omega)
        else
          if h_7097988371408172649 : n ≤ 7097988371408172649 then
            if h_7077948779083996259 : n ≤ 7077948779083996259 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07734 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07735 n (by omega) (by omega)
          else
            if h_7118084903512041359 : n ≤ 7118084903512041359 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07736 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07737 n (by omega) (by omega)
