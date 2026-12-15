-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp103
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:15:56.001453+00:00
-- url     : https://prove2.me/submissions/bc2b8184-0eb4-4933-b6da-3287ea10cb9f

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_d1.hex_5b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05101
import Theorems.hex_06.hex_ba.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05102
import Theorems.hex_ec.hex_0b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05103
import Theorems.hex_b8.hex_3a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05104
import Theorems.hex_eb.hex_ad.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05105
import Theorems.hex_a0.hex_d6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05106
import Theorems.hex_c7.hex_32.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05107
import Theorems.hex_7d.hex_94.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05108
import Theorems.hex_aa.hex_12.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05109
import Theorems.hex_cf.hex_90.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05110
import Theorems.hex_5a.hex_99.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05111
import Theorems.hex_35.hex_27.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05112
import Theorems.hex_47.hex_b6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05113
import Theorems.hex_d6.hex_a3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05114
import Theorems.hex_a4.hex_25.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05115
import Theorems.hex_6b.hex_78.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05116
import Theorems.hex_4c.hex_1d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05117
import Theorems.hex_c6.hex_3a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05118
import Theorems.hex_f0.hex_10.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05119
import Theorems.hex_a8.hex_70.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05120
import Theorems.hex_ac.hex_e0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05121
import Theorems.hex_63.hex_2d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05122
import Theorems.hex_6e.hex_b2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05123
import Theorems.hex_ba.hex_58.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05124
import Theorems.hex_ce.hex_4e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05125
import Theorems.hex_f7.hex_6d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05126
import Theorems.hex_7b.hex_78.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05127
import Theorems.hex_7a.hex_5d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05128
import Theorems.hex_4c.hex_37.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05129
import Theorems.hex_65.hex_89.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05130
import Theorems.hex_1e.hex_5d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05131
import Theorems.hex_22.hex_ed.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05132
import Theorems.hex_f1.hex_45.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05133
import Theorems.hex_05.hex_19.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05134
import Theorems.hex_ae.hex_95.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05135
import Theorems.hex_c4.hex_41.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05136
import Theorems.hex_0f.hex_e0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05137
import Theorems.hex_5a.hex_02.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05138
import Theorems.hex_40.hex_e6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05139
import Theorems.hex_67.hex_15.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05140
import Theorems.hex_ff.hex_01.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05141
import Theorems.hex_38.hex_30.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05142
import Theorems.hex_fd.hex_0c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05143
import Theorems.hex_4b.hex_e3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05144
import Theorems.hex_08.hex_7a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05145
import Theorems.hex_87.hex_77.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05146
import Theorems.hex_d7.hex_59.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05147
import Theorems.hex_1f.hex_fc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05148
import Theorems.hex_d4.hex_6d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05149
import Theorems.hex_17.hex_97.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05150

theorem solution (n : Nat)
    (hn : 4128840276810539 < n) (hupper : n <= 4755668462802073) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_4431176030707537 : n ≤ 4431176030707537 then
    if h_4271304040662937 : n ≤ 4271304040662937 then
      if h_4199467093489133 : n ≤ 4199467093489133 then
        if h_4164004932187651 : n ≤ 4164004932187651 then
          if h_4140526170383107 : n ≤ 4140526170383107 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05101 n (by omega) (by omega)
          else
            if h_4152248812269641 : n ≤ 4152248812269641 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05102 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05103 n (by omega) (by omega)
        else
          if h_4175791108343909 : n ≤ 4175791108343909 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05104 n (by omega) (by omega)
          else
            if h_4187613228265801 : n ≤ 4187613228265801 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05105 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05106 n (by omega) (by omega)
      else
        if h_4235234637475181 : n ≤ 4235234637475181 then
          if h_4211356143809831 : n ≤ 4211356143809831 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05107 n (by omega) (by omega)
          else
            if h_4223278500773609 : n ≤ 4223278500773609 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05108 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05109 n (by omega) (by omega)
        else
          if h_4247222789123693 : n ≤ 4247222789123693 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05110 n (by omega) (by omega)
          else
            if h_4259245376408137 : n ≤ 4259245376408137 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05111 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05112 n (by omega) (by omega)
    else
      if h_4344355922446363 : n ≤ 4344355922446363 then
        if h_4307679963375301 : n ≤ 4307679963375301 then
          if h_4283395324074677 : n ≤ 4283395324074677 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05113 n (by omega) (by omega)
          else
            if h_4295520083308379 : n ≤ 4295520083308379 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05114 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05115 n (by omega) (by omega)
        else
          if h_4319874641061403 : n ≤ 4319874641061403 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05116 n (by omega) (by omega)
          else
            if h_4332090765682033 : n ≤ 4332090765682033 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05117 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05118 n (by omega) (by omega)
      else
        if h_4381353490106101 : n ≤ 4381353490106101 then
          if h_4356655833072443 : n ≤ 4356655833072443 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05119 n (by omega) (by omega)
          else
            if h_4368983837086387 : n ≤ 4368983837086387 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05120 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05121 n (by omega) (by omega)
        else
          if h_4406193570742151 : n ≤ 4406193570742151 then
            if h_4393756134394217 : n ≤ 4393756134394217 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05122 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05123 n (by omega) (by omega)
          else
            if h_4418666666640911 : n ≤ 4418666666640911 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05124 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05125 n (by omega) (by omega)
  else
    if h_4584066825754729 : n ≤ 4584066825754729 then
      if h_4506979744027597 : n ≤ 4506979744027597 then
        if h_4468915566453563 : n ≤ 4468915566453563 then
          if h_4443720807000697 : n ≤ 4443720807000697 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05126 n (by omega) (by omega)
          else
            if h_4456299467448523 : n ≤ 4456299467448523 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05127 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05128 n (by omega) (by omega)
        else
          if h_4481567167805183 : n ≤ 4481567167805183 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05129 n (by omega) (by omega)
          else
            if h_4494255291834809 : n ≤ 4494255291834809 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05130 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05131 n (by omega) (by omega)
      else
        if h_4545357705227147 : n ≤ 4545357705227147 then
          if h_4519740202517833 : n ≤ 4519740202517833 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05132 n (by omega) (by omega)
          else
            if h_4532524886542637 : n ≤ 4532524886542637 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05133 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05134 n (by omega) (by omega)
        else
          if h_4558223920505951 : n ≤ 4558223920505951 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05135 n (by omega) (by omega)
          else
            if h_4571128601859619 : n ≤ 4571128601859619 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05136 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05137 n (by omega) (by omega)
    else
      if h_4662484092893401 : n ≤ 4662484092893401 then
        if h_4623110328203291 : n ≤ 4623110328203291 then
          if h_4597042993188259 : n ≤ 4597042993188259 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05138 n (by omega) (by omega)
          else
            if h_4610058422869321 : n ≤ 4610058422869321 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05139 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05140 n (by omega) (by omega)
        else
          if h_4636198119140233 : n ≤ 4636198119140233 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05141 n (by omega) (by omega)
          else
            if h_4649323773173951 : n ≤ 4649323773173951 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05142 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05143 n (by omega) (by omega)
      else
        if h_4702196385529711 : n ≤ 4702196385529711 then
          if h_4675684899839827 : n ≤ 4675684899839827 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05144 n (by omega) (by omega)
          else
            if h_4688922577776533 : n ≤ 4688922577776533 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05145 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05146 n (by omega) (by omega)
        else
          if h_4728857365504333 : n ≤ 4728857365504333 then
            if h_4715507221761079 : n ≤ 4715507221761079 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05147 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05148 n (by omega) (by omega)
          else
            if h_4742245797926369 : n ≤ 4742245797926369 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05149 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05150 n (by omega) (by omega)
