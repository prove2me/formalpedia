-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp023
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:14:46.082594+00:00
-- url     : https://prove2.me/submissions/05464d84-772c-4f78-8cda-8f647bd18c40

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_c8.hex_0f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01101
import Theorems.hex_14.hex_a8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01102
import Theorems.hex_fe.hex_cb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01103
import Theorems.hex_87.hex_42.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01104
import Theorems.hex_6a.hex_f0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01105
import Theorems.hex_e9.hex_67.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01106
import Theorems.hex_f6.hex_ee.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01107
import Theorems.hex_a2.hex_17.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01108
import Theorems.hex_43.hex_74.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01109
import Theorems.hex_f8.hex_eb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01110
import Theorems.hex_9b.hex_ac.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01111
import Theorems.hex_da.hex_46.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01112
import Theorems.hex_7e.hex_6e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01113
import Theorems.hex_50.hex_a3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01114
import Theorems.hex_be.hex_12.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01115
import Theorems.hex_e9.hex_b7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01116
import Theorems.hex_51.hex_a3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01117
import Theorems.hex_d6.hex_20.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01118
import Theorems.hex_0a.hex_8c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01119
import Theorems.hex_b9.hex_03.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01120
import Theorems.hex_79.hex_b8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01121
import Theorems.hex_da.hex_5e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01122
import Theorems.hex_b4.hex_1a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01123
import Theorems.hex_e7.hex_88.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01124
import Theorems.hex_87.hex_6c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01125
import Theorems.hex_ff.hex_75.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01126
import Theorems.hex_39.hex_73.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01127
import Theorems.hex_d6.hex_f9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01128
import Theorems.hex_e4.hex_29.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01129
import Theorems.hex_2c.hex_ad.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01130
import Theorems.hex_48.hex_42.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01131
import Theorems.hex_56.hex_0f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01132
import Theorems.hex_6f.hex_42.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01133
import Theorems.hex_37.hex_18.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01134
import Theorems.hex_f2.hex_74.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01135
import Theorems.hex_39.hex_1f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01136
import Theorems.hex_be.hex_2e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01137
import Theorems.hex_d8.hex_4f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01138
import Theorems.hex_69.hex_c8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01139
import Theorems.hex_af.hex_24.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01140
import Theorems.hex_f1.hex_31.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01141
import Theorems.hex_a7.hex_ad.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01142
import Theorems.hex_5f.hex_02.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01143
import Theorems.hex_92.hex_69.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01144
import Theorems.hex_16.hex_36.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01145
import Theorems.hex_7b.hex_d7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01146
import Theorems.hex_da.hex_76.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01147
import Theorems.hex_79.hex_d5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01148
import Theorems.hex_18.hex_be.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01149
import Theorems.hex_79.hex_a0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01150

theorem solution (n : Nat)
    (hn : 129985561751 < n) (hupper : n <= 147252479863) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_138347396417 : n ≤ 138347396417 then
    if h_133933608521 : n ≤ 133933608521 then
      if h_131944681513 : n ≤ 131944681513 then
        if h_130961424161 : n ≤ 130961424161 then
          if h_130310031013 : n ≤ 130310031013 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01101 n (by omega) (by omega)
          else
            if h_130635317789 : n ≤ 130635317789 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01102 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01103 n (by omega) (by omega)
        else
          if h_131288352163 : n ≤ 131288352163 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01104 n (by omega) (by omega)
          else
            if h_131616103987 : n ≤ 131616103987 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01105 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01106 n (by omega) (by omega)
      else
        if h_132935390701 : n ≤ 132935390701 then
          if h_132274087087 : n ≤ 132274087087 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01107 n (by omega) (by omega)
          else
            if h_132604322803 : n ≤ 132604322803 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01108 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01109 n (by omega) (by omega)
        else
          if h_133267292773 : n ≤ 133267292773 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01110 n (by omega) (by omega)
          else
            if h_133600031371 : n ≤ 133600031371 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01111 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01112 n (by omega) (by omega)
    else
      if h_135952800553 : n ≤ 135952800553 then
        if h_134939392571 : n ≤ 134939392571 then
          if h_134268026341 : n ≤ 134268026341 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01113 n (by omega) (by omega)
          else
            if h_134603286971 : n ≤ 134603286971 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01114 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01115 n (by omega) (by omega)
        else
          if h_135276345229 : n ≤ 135276345229 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01116 n (by omega) (by omega)
          else
            if h_135614147173 : n ≤ 135614147173 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01117 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01118 n (by omega) (by omega)
      else
        if h_136973890751 : n ≤ 136973890751 then
          if h_136292307509 : n ≤ 136292307509 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01119 n (by omega) (by omega)
          else
            if h_136632670241 : n ≤ 136632670241 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01120 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01121 n (by omega) (by omega)
        else
          if h_137658914581 : n ≤ 137658914581 then
            if h_137315971489 : n ≤ 137315971489 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01122 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01123 n (by omega) (by omega)
          else
            if h_138002722163 : n ≤ 138002722163 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01124 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01125 n (by omega) (by omega)
  else
    if h_142551898351 : n ≤ 142551898351 then
      if h_140433766591 : n ≤ 140433766591 then
        if h_139386641521 : n ≤ 139386641521 then
          if h_138692939597 : n ≤ 138692939597 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01126 n (by omega) (by omega)
          else
            if h_139039353907 : n ≤ 139039353907 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01127 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01128 n (by omega) (by omega)
        else
          if h_139734804707 : n ≤ 139734804707 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01129 n (by omega) (by omega)
          else
            if h_140083845647 : n ≤ 140083845647 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01130 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01131 n (by omega) (by omega)
      else
        if h_141488831903 : n ≤ 141488831903 then
          if h_140784569767 : n ≤ 140784569767 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01132 n (by omega) (by omega)
          else
            if h_141136257421 : n ≤ 141136257421 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01133 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01134 n (by omega) (by omega)
        else
          if h_141842295379 : n ≤ 141842295379 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01135 n (by omega) (by omega)
          else
            if h_142196650117 : n ≤ 142196650117 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01136 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01137 n (by omega) (by omega)
    else
      if h_144702279853 : n ≤ 144702279853 then
        if h_143623027049 : n ≤ 143623027049 then
          if h_142908042337 : n ≤ 142908042337 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01138 n (by omega) (by omega)
          else
            if h_143265084511 : n ≤ 143265084511 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01139 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01140 n (by omega) (by omega)
        else
          if h_143981872241 : n ≤ 143981872241 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01141 n (by omega) (by omega)
          else
            if h_144341622419 : n ≤ 144341622419 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01142 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01143 n (by omega) (by omega)
      else
        if h_145789718779 : n ≤ 145789718779 then
          if h_145063846847 : n ≤ 145063846847 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01144 n (by omega) (by omega)
          else
            if h_145426325669 : n ≤ 145426325669 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01145 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01146 n (by omega) (by omega)
        else
          if h_146519256937 : n ≤ 146519256937 then
            if h_146154028421 : n ≤ 146154028421 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01147 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01148 n (by omega) (by omega)
          else
            if h_146885406631 : n ≤ 146885406631 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01149 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01150 n (by omega) (by omega)
