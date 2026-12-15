-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp143
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:15:20.059659+00:00
-- url     : https://prove2.me/submissions/46ffc2c1-e13b-4ccb-8ecd-3c2ffaec793a

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_7b.hex_00.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07101
import Theorems.hex_45.hex_11.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07102
import Theorems.hex_4d.hex_fe.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07103
import Theorems.hex_56.hex_86.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07104
import Theorems.hex_6c.hex_5b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07105
import Theorems.hex_2a.hex_fe.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07106
import Theorems.hex_ab.hex_28.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07107
import Theorems.hex_2e.hex_f1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07108
import Theorems.hex_ae.hex_47.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07109
import Theorems.hex_f5.hex_52.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07110
import Theorems.hex_27.hex_d6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07111
import Theorems.hex_7d.hex_e5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07112
import Theorems.hex_c6.hex_1c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07113
import Theorems.hex_05.hex_ec.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07114
import Theorems.hex_76.hex_7f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07115
import Theorems.hex_29.hex_0e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07116
import Theorems.hex_ea.hex_cb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07117
import Theorems.hex_a6.hex_8c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07118
import Theorems.hex_0f.hex_16.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07119
import Theorems.hex_b5.hex_78.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07120
import Theorems.hex_03.hex_91.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07121
import Theorems.hex_52.hex_d8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07122
import Theorems.hex_78.hex_bd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07123
import Theorems.hex_47.hex_bd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07124
import Theorems.hex_43.hex_c9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07125
import Theorems.hex_c0.hex_18.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07126
import Theorems.hex_c5.hex_25.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07127
import Theorems.hex_a2.hex_c2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07128
import Theorems.hex_c3.hex_a3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07129
import Theorems.hex_ef.hex_c2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07130
import Theorems.hex_e6.hex_b9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07131
import Theorems.hex_41.hex_1a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07132
import Theorems.hex_a2.hex_20.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07133
import Theorems.hex_e1.hex_49.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07134
import Theorems.hex_72.hex_d3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07135
import Theorems.hex_bf.hex_8c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07136
import Theorems.hex_da.hex_e2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07137
import Theorems.hex_29.hex_84.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07138
import Theorems.hex_24.hex_d3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07139
import Theorems.hex_4b.hex_81.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07140
import Theorems.hex_53.hex_7d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07141
import Theorems.hex_10.hex_00.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07142
import Theorems.hex_f7.hex_c7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07143
import Theorems.hex_0d.hex_a0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07144
import Theorems.hex_88.hex_7f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07145
import Theorems.hex_be.hex_9c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07146
import Theorems.hex_53.hex_dc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07147
import Theorems.hex_78.hex_b9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07148
import Theorems.hex_97.hex_92.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07149

theorem solution (n : Nat)
    (hn : 1178786480577465181 < n) (hupper : n <= 1353944432269289611) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_1261548803847268483 : n ≤ 1261548803847268483 then
    if h_1219465769770462943 : n ≤ 1219465769770462943 then
      if h_1198953639349322873 : n ≤ 1198953639349322873 then
        if h_1188827320761865601 : n ≤ 1188827320761865601 then
          if h_1182123964986060949 : n ≤ 1182123964986060949 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07101 n (by omega) (by omega)
          else
            if h_1185470905665116827 : n ≤ 1185470905665116827 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07102 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07103 n (by omega) (by omega)
        else
          if h_1192193217078027589 : n ≤ 1192193217078027589 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07104 n (by omega) (by omega)
          else
            if h_1195568660866762739 : n ≤ 1195568660866762739 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07105 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07106 n (by omega) (by omega)
      else
        if h_1209166275810566653 : n ≤ 1209166275810566653 then
          if h_1202348231996293289 : n ≤ 1202348231996293289 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07107 n (by omega) (by omega)
          else
            if h_1205752435164817913 : n ≤ 1205752435164817913 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07108 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07109 n (by omega) (by omega)
        else
          if h_1212589703838662491 : n ≤ 1212589703838662491 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07110 n (by omega) (by omega)
          else
            if h_1216022898437096479 : n ≤ 1216022898437096479 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07111 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07112 n (by omega) (by omega)
    else
      if h_1240328875918811093 : n ≤ 1240328875918811093 then
        if h_1229853022283068009 : n ≤ 1229853022283068009 then
          if h_1222918435783164629 : n ≤ 1222918435783164629 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07113 n (by omega) (by omega)
          else
            if h_1226380808752873129 : n ≤ 1226380808752873129 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07114 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07115 n (by omega) (by omega)
        else
          if h_1233335104041449147 : n ≤ 1233335104041449147 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07116 n (by omega) (by omega)
          else
            if h_1236827041566842647 : n ≤ 1236827041566842647 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07117 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07118 n (by omega) (by omega)
      else
        if h_1250893876034945189 : n ≤ 1250893876034945189 then
          if h_1243840567744184519 : n ≤ 1243840567744184519 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07119 n (by omega) (by omega)
          else
            if h_1247362240854987833 : n ≤ 1247362240854987833 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07120 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07121 n (by omega) (by omega)
        else
          if h_1254435449603895371 : n ≤ 1254435449603895371 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07122 n (by omega) (by omega)
          else
            if h_1257987130739145649 : n ≤ 1257987130739145649 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07123 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07124 n (by omega) (by omega)
  else
    if h_1305084074806593203 : n ≤ 1305084074806593203 then
      if h_1283131678982164261 : n ≤ 1283131678982164261 then
        if h_1272294446521715989 : n ≤ 1272294446521715989 then
          if h_1265120480796966967 : n ≤ 1265120480796966967 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07125 n (by omega) (by omega)
          else
            if h_1268702372760500023 : n ≤ 1268702372760500023 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07126 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07127 n (by omega) (by omega)
        else
          if h_1275896658710389357 : n ≤ 1275896658710389357 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07128 n (by omega) (by omega)
          else
            if h_1279509003457452011 : n ≤ 1279509003457452011 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07129 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07130 n (by omega) (by omega)
      else
        if h_1294061324160156241 : n ≤ 1294061324160156241 then
          if h_1286764584699078239 : n ≤ 1286764584699078239 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07131 n (by omega) (by omega)
          else
            if h_1290407810730828011 : n ≤ 1290407810730828011 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07132 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07133 n (by omega) (by omega)
        else
          if h_1297725206181910267 : n ≤ 1297725206181910267 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07134 n (by omega) (by omega)
          else
            if h_1301399423913979469 : n ≤ 1301399423913979469 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07135 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07136 n (by omega) (by omega)
    else
      if h_1327412022538699333 : n ≤ 1327412022538699333 then
        if h_1316200698828449887 : n ≤ 1316200698828449887 then
          if h_1308779141993715697 : n ≤ 1308779141993715697 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07137 n (by omega) (by omega)
          else
            if h_1312484652280368871 : n ≤ 1312484652280368871 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07138 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07139 n (by omega) (by omega)
        else
          if h_1319927248912351721 : n ≤ 1319927248912351721 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07140 n (by omega) (by omega)
          else
            if h_1323664352420169047 : n ≤ 1323664352420169047 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07141 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07142 n (by omega) (by omega)
      else
        if h_1338718666082791901 : n ≤ 1338718666082791901 then
          if h_1331170314057418717 : n ≤ 1331170314057418717 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07143 n (by omega) (by omega)
          else
            if h_1334939152306073023 : n ≤ 1334939152306073023 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07144 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07145 n (by omega) (by omega)
        else
          if h_1346310033571174643 : n ≤ 1346310033571174643 then
            if h_1342508982383126353 : n ≤ 1342508982383126353 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07146 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07147 n (by omega) (by omega)
          else
            if h_1350121847271491977 : n ≤ 1350121847271491977 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07148 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07149 n (by omega) (by omega)
