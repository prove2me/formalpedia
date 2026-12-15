-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp005
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:12:54.220481+00:00
-- url     : https://prove2.me/submissions/a2e51dac-6cf6-4def-aec9-a6fabb4f9640

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_fa.hex_40.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00201
import Theorems.hex_bf.hex_89.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00202
import Theorems.hex_c7.hex_17.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00203
import Theorems.hex_46.hex_80.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00204
import Theorems.hex_a9.hex_b5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00205
import Theorems.hex_2a.hex_8b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00206
import Theorems.hex_8f.hex_44.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00207
import Theorems.hex_98.hex_49.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00208
import Theorems.hex_f1.hex_99.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00209
import Theorems.hex_75.hex_dd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00210
import Theorems.hex_72.hex_5a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00211
import Theorems.hex_85.hex_e6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00212
import Theorems.hex_f5.hex_f0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00213
import Theorems.hex_5d.hex_f7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00214
import Theorems.hex_fb.hex_e2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00215
import Theorems.hex_24.hex_87.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00216
import Theorems.hex_28.hex_7f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00217
import Theorems.hex_03.hex_19.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00218
import Theorems.hex_8a.hex_40.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00219
import Theorems.hex_cc.hex_41.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00220
import Theorems.hex_f6.hex_cc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00221
import Theorems.hex_65.hex_a7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00222
import Theorems.hex_5d.hex_9b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00223
import Theorems.hex_d6.hex_0e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00224
import Theorems.hex_2b.hex_28.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00225
import Theorems.hex_b4.hex_9f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00226
import Theorems.hex_78.hex_9e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00227
import Theorems.hex_b3.hex_93.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00228
import Theorems.hex_22.hex_29.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00229
import Theorems.hex_52.hex_c9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00230
import Theorems.hex_08.hex_3e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00231
import Theorems.hex_67.hex_75.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00232
import Theorems.hex_63.hex_0d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00233
import Theorems.hex_42.hex_77.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00234
import Theorems.hex_ae.hex_58.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00235
import Theorems.hex_fd.hex_75.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00236
import Theorems.hex_0c.hex_19.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00237
import Theorems.hex_b5.hex_48.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00238
import Theorems.hex_c8.hex_2d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00239
import Theorems.hex_01.hex_7c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00240
import Theorems.hex_a7.hex_79.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00241
import Theorems.hex_1c.hex_d9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00242
import Theorems.hex_13.hex_fa.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00243
import Theorems.hex_30.hex_65.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00244
import Theorems.hex_92.hex_1f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00245
import Theorems.hex_80.hex_d6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00246
import Theorems.hex_12.hex_d6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00247
import Theorems.hex_c6.hex_d1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00248
import Theorems.hex_89.hex_80.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00249
import Theorems.hex_11.hex_96.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00250

theorem solution (n : Nat)
    (hn : 16558044781 < n) (hupper : n <= 18481081387) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_17491971733 : n ≤ 17491971733 then
    if h_16999649767 : n ≤ 16999649767 then
      if h_16777328921 : n ≤ 16777328921 then
        if h_16667310059 : n ≤ 16667310059 then
          if h_16594383131 : n ≤ 16594383131 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00201 n (by omega) (by omega)
          else
            if h_16630804811 : n ≤ 16630804811 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00202 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00203 n (by omega) (by omega)
        else
          if h_16703899021 : n ≤ 16703899021 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00204 n (by omega) (by omega)
          else
            if h_16740571849 : n ≤ 16740571849 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00205 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00206 n (by omega) (by omega)
      else
        if h_16888107043 : n ≤ 16888107043 then
          if h_16814170363 : n ≤ 16814170363 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00207 n (by omega) (by omega)
          else
            if h_16851096319 : n ≤ 16851096319 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00208 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00209 n (by omega) (by omega)
        else
          if h_16925202719 : n ≤ 16925202719 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00210 n (by omega) (by omega)
          else
            if h_16962383567 : n ≤ 16962383567 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00211 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00212 n (by omega) (by omega)
    else
      if h_17225050937 : n ≤ 17225050937 then
        if h_17111962537 : n ≤ 17111962537 then
          if h_17037001511 : n ≤ 17037001511 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00213 n (by omega) (by omega)
          else
            if h_17074439051 : n ≤ 17074439051 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00214 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00215 n (by omega) (by omega)
        else
          if h_17149572169 : n ≤ 17149572169 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00216 n (by omega) (by omega)
          else
            if h_17187268249 : n ≤ 17187268249 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00217 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00218 n (by omega) (by omega)
      else
        if h_17338920601 : n ≤ 17338920601 then
          if h_17262920417 : n ≤ 17262920417 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00219 n (by omega) (by omega)
          else
            if h_17300876899 : n ≤ 17300876899 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00220 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00221 n (by omega) (by omega)
        else
          if h_17415270491 : n ≤ 17415270491 then
            if h_17377051729 : n ≤ 17377051729 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00222 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00223 n (by omega) (by omega)
          else
            if h_17453577067 : n ≤ 17453577067 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00224 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00225 n (by omega) (by omega)
  else
    if h_17959652959 : n ≤ 17959652959 then
      if h_17724200609 : n ≤ 17724200609 then
        if h_17607686171 : n ≤ 17607686171 then
          if h_17530454653 : n ≤ 17530454653 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00226 n (by omega) (by omega)
          else
            if h_17569026067 : n ≤ 17569026067 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00227 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00228 n (by omega) (by omega)
        else
          if h_17646435091 : n ≤ 17646435091 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00229 n (by omega) (by omega)
          else
            if h_17685273181 : n ≤ 17685273181 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00230 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00231 n (by omega) (by omega)
      else
        if h_17841520909 : n ≤ 17841520909 then
          if h_17763217543 : n ≤ 17763217543 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00232 n (by omega) (by omega)
          else
            if h_17802324259 : n ≤ 17802324259 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00233 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00234 n (by omega) (by omega)
        else
          if h_17880807761 : n ≤ 17880807761 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00235 n (by omega) (by omega)
          else
            if h_17920185053 : n ≤ 17920185053 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00236 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00237 n (by omega) (by omega)
    else
      if h_18198375527 : n ≤ 18198375527 then
        if h_18078602483 : n ≤ 18078602483 then
          if h_17999211701 : n ≤ 17999211701 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00238 n (by omega) (by omega)
          else
            if h_18038861447 : n ≤ 18038861447 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00239 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00240 n (by omega) (by omega)
        else
          if h_18118435051 : n ≤ 18118435051 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00241 n (by omega) (by omega)
          else
            if h_18158359321 : n ≤ 18158359321 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00242 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00243 n (by omega) (by omega)
      else
        if h_18318977867 : n ≤ 18318977867 then
          if h_18238483871 : n ≤ 18238483871 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00244 n (by omega) (by omega)
          else
            if h_18278684569 : n ≤ 18278684569 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00245 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00246 n (by omega) (by omega)
        else
          if h_18399843107 : n ≤ 18399843107 then
            if h_18359363959 : n ≤ 18359363959 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00247 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00248 n (by omega) (by omega)
          else
            if h_18440415529 : n ≤ 18440415529 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00249 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00250 n (by omega) (by omega)
