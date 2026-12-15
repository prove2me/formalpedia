-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp022
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:14:46.015286+00:00
-- url     : https://prove2.me/submissions/258732e8-b781-43d9-ac3e-e8973ff7f432

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_ec.hex_3a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01051
import Theorems.hex_28.hex_47.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01052
import Theorems.hex_4b.hex_e0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01053
import Theorems.hex_aa.hex_fa.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01054
import Theorems.hex_6d.hex_ef.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01055
import Theorems.hex_fe.hex_d3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01056
import Theorems.hex_d9.hex_57.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01057
import Theorems.hex_33.hex_6c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01058
import Theorems.hex_9f.hex_43.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01059
import Theorems.hex_35.hex_84.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01060
import Theorems.hex_a7.hex_b8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01061
import Theorems.hex_b7.hex_74.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01062
import Theorems.hex_c8.hex_1e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01063
import Theorems.hex_d5.hex_7f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01064
import Theorems.hex_f2.hex_2f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01065
import Theorems.hex_b2.hex_a1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01066
import Theorems.hex_cc.hex_52.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01067
import Theorems.hex_5e.hex_79.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01068
import Theorems.hex_0e.hex_02.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01069
import Theorems.hex_87.hex_ba.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01070
import Theorems.hex_ea.hex_e6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01071
import Theorems.hex_17.hex_4f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01072
import Theorems.hex_68.hex_d8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01073
import Theorems.hex_3c.hex_f0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01074
import Theorems.hex_4e.hex_59.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01075
import Theorems.hex_c9.hex_73.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01076
import Theorems.hex_44.hex_66.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01077
import Theorems.hex_9e.hex_bf.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01078
import Theorems.hex_66.hex_c9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01079
import Theorems.hex_b7.hex_c3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01080
import Theorems.hex_35.hex_c1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01081
import Theorems.hex_7f.hex_72.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01082
import Theorems.hex_a9.hex_33.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01083
import Theorems.hex_40.hex_b6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01084
import Theorems.hex_96.hex_24.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01085
import Theorems.hex_4a.hex_0b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01086
import Theorems.hex_8c.hex_4e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01087
import Theorems.hex_7e.hex_e2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01088
import Theorems.hex_f4.hex_58.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01089
import Theorems.hex_ab.hex_3e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01090
import Theorems.hex_7e.hex_5e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01091
import Theorems.hex_0d.hex_6a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01092
import Theorems.hex_43.hex_44.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01093
import Theorems.hex_c9.hex_d0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01094
import Theorems.hex_b4.hex_4c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01095
import Theorems.hex_05.hex_ba.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01096
import Theorems.hex_51.hex_d0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01097
import Theorems.hex_8e.hex_dc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01098
import Theorems.hex_2a.hex_e4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01099
import Theorems.hex_e2.hex_da.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01100

theorem solution (n : Nat)
    (hn : 114760011811 < n) (hupper : n <= 129985561751) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_122133550699 : n ≤ 122133550699 then
    if h_118241500501 : n ≤ 118241500501 then
      if h_116487629033 : n ≤ 116487629033 then
        if h_115620563579 : n ≤ 115620563579 then
          if h_115046141713 : n ≤ 115046141713 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01051 n (by omega) (by omega)
          else
            if h_115332991681 : n ≤ 115332991681 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01052 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01053 n (by omega) (by omega)
        else
          if h_115908859223 : n ≤ 115908859223 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01054 n (by omega) (by omega)
          else
            if h_116197880389 : n ≤ 116197880389 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01055 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01056 n (by omega) (by omega)
      else
        if h_117361257877 : n ≤ 117361257877 then
          if h_116778106957 : n ≤ 116778106957 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01057 n (by omega) (by omega)
          else
            if h_117069315859 : n ≤ 117069315859 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01058 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01059 n (by omega) (by omega)
        else
          if h_117653934793 : n ≤ 117653934793 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01060 n (by omega) (by omega)
          else
            if h_117947348381 : n ≤ 117947348381 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01061 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01062 n (by omega) (by omega)
    else
      if h_120022029349 : n ≤ 120022029349 then
        if h_119128407329 : n ≤ 119128407329 then
          if h_118536393163 : n ≤ 118536393163 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01063 n (by omega) (by omega)
          else
            if h_118832028113 : n ≤ 118832028113 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01064 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01065 n (by omega) (by omega)
        else
          if h_119425532671 : n ≤ 119425532671 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01066 n (by omega) (by omega)
          else
            if h_119723406037 : n ≤ 119723406037 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01067 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01068 n (by omega) (by omega)
      else
        if h_120922417841 : n ≤ 120922417841 then
          if h_120321404479 : n ≤ 120321404479 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01069 n (by omega) (by omega)
          else
            if h_120621533327 : n ≤ 120621533327 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01070 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01071 n (by omega) (by omega)
        else
          if h_121526461379 : n ≤ 121526461379 then
            if h_121224059927 : n ≤ 121224059927 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01072 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01073 n (by omega) (by omega)
          else
            if h_121829624353 : n ≤ 121829624353 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01074 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01075 n (by omega) (by omega)
  else
    if h_125840919227 : n ≤ 125840919227 then
      if h_123973248071 : n ≤ 123973248071 then
        if h_123049929269 : n ≤ 123049929269 then
          if h_122438242331 : n ≤ 122438242331 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01076 n (by omega) (by omega)
          else
            if h_122743701211 : n ≤ 122743701211 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01077 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01078 n (by omega) (by omega)
        else
          if h_123356928473 : n ≤ 123356928473 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01079 n (by omega) (by omega)
          else
            if h_123664700717 : n ≤ 123664700717 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01080 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01081 n (by omega) (by omega)
      else
        if h_124903560319 : n ≤ 124903560319 then
          if h_124282572499 : n ≤ 124282572499 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01082 n (by omega) (by omega)
          else
            if h_124592675869 : n ≤ 124592675869 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01083 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01084 n (by omega) (by omega)
        else
          if h_125215227701 : n ≤ 125215227701 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01085 n (by omega) (by omega)
          else
            if h_125527679911 : n ≤ 125527679911 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01086 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01087 n (by omega) (by omega)
    else
      if h_127736993987 : n ≤ 127736993987 then
        if h_126785379103 : n ≤ 126785379103 then
          if h_126154947563 : n ≤ 126154947563 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01088 n (by omega) (by omega)
          else
            if h_126469766837 : n ≤ 126469766837 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01089 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01090 n (by omega) (by omega)
        else
          if h_127101786367 : n ≤ 127101786367 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01091 n (by omega) (by omega)
          else
            if h_127418990659 : n ≤ 127418990659 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01092 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01093 n (by omega) (by omega)
      else
        if h_128695818557 : n ≤ 128695818557 then
          if h_128055798379 : n ≤ 128055798379 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01094 n (by omega) (by omega)
          else
            if h_128375405861 : n ≤ 128375405861 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01095 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01096 n (by omega) (by omega)
        else
          if h_129339067541 : n ≤ 129339067541 then
            if h_129017038429 : n ≤ 129017038429 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01097 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01098 n (by omega) (by omega)
          else
            if h_129661907933 : n ≤ 129661907933 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01099 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01100 n (by omega) (by omega)
