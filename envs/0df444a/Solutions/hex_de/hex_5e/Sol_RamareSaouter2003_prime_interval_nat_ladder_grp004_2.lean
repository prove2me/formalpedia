-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp004
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:12:54.273476+00:00
-- url     : https://prove2.me/submissions/f333043b-1e56-4d11-a67c-7662e3fe64f3

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_23.hex_57.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00151
import Theorems.hex_5d.hex_7a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00152
import Theorems.hex_35.hex_a1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00153
import Theorems.hex_ad.hex_d3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00154
import Theorems.hex_09.hex_a0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00155
import Theorems.hex_62.hex_66.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00156
import Theorems.hex_99.hex_58.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00157
import Theorems.hex_b5.hex_52.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00158
import Theorems.hex_05.hex_89.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00159
import Theorems.hex_d9.hex_e5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00160
import Theorems.hex_12.hex_e0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00161
import Theorems.hex_93.hex_d6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00162
import Theorems.hex_be.hex_0c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00163
import Theorems.hex_1e.hex_1d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00164
import Theorems.hex_f3.hex_c0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00165
import Theorems.hex_cf.hex_f4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00166
import Theorems.hex_42.hex_ca.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00167
import Theorems.hex_d2.hex_5a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00168
import Theorems.hex_59.hex_23.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00169
import Theorems.hex_c2.hex_f0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00170
import Theorems.hex_a9.hex_ad.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00171
import Theorems.hex_df.hex_ac.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00172
import Theorems.hex_09.hex_25.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00173
import Theorems.hex_7a.hex_e4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00174
import Theorems.hex_35.hex_09.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00175
import Theorems.hex_6a.hex_90.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00176
import Theorems.hex_05.hex_29.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00177
import Theorems.hex_d4.hex_56.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00178
import Theorems.hex_f9.hex_3f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00179
import Theorems.hex_70.hex_e2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00180
import Theorems.hex_17.hex_2f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00181
import Theorems.hex_46.hex_bd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00182
import Theorems.hex_5e.hex_81.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00183
import Theorems.hex_0d.hex_5f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00184
import Theorems.hex_a3.hex_9a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00185
import Theorems.hex_d8.hex_91.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00186
import Theorems.hex_54.hex_51.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00187
import Theorems.hex_a4.hex_fc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00188
import Theorems.hex_da.hex_21.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00189
import Theorems.hex_89.hex_36.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00190
import Theorems.hex_25.hex_02.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00191
import Theorems.hex_d9.hex_be.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00192
import Theorems.hex_08.hex_5d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00193
import Theorems.hex_d1.hex_ac.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00194
import Theorems.hex_1b.hex_2c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00195
import Theorems.hex_5a.hex_6f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00196
import Theorems.hex_97.hex_44.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00197
import Theorems.hex_10.hex_9f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00198
import Theorems.hex_ab.hex_9b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00199
import Theorems.hex_f5.hex_06.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00200

theorem solution (n : Nat)
    (hn : 14843139557 < n) (hupper : n <= 16558044781) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_15676102961 : n ≤ 15676102961 then
    if h_15237032257 : n ≤ 15237032257 then
      if h_15038738063 : n ≤ 15038738063 then
        if h_14940604223 : n ≤ 14940604223 then
          if h_14875553747 : n ≤ 14875553747 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00151 n (by omega) (by omega)
          else
            if h_14908041901 : n ≤ 14908041901 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00152 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00153 n (by omega) (by omega)
        else
          if h_14973240929 : n ≤ 14973240929 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00154 n (by omega) (by omega)
          else
            if h_15005952109 : n ≤ 15005952109 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00155 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00156 n (by omega) (by omega)
      else
        if h_15137545853 : n ≤ 15137545853 then
          if h_15071598901 : n ≤ 15071598901 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00157 n (by omega) (by omega)
          else
            if h_15104534719 : n ≤ 15104534719 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00158 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00159 n (by omega) (by omega)
        else
          if h_15170632333 : n ≤ 15170632333 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00160 n (by omega) (by omega)
          else
            if h_15203794343 : n ≤ 15203794343 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00161 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00162 n (by omega) (by omega)
    else
      if h_15438061027 : n ≤ 15438061027 then
        if h_15337202369 : n ≤ 15337202369 then
          if h_15270346127 : n ≤ 15270346127 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00163 n (by omega) (by omega)
          else
            if h_15303736087 : n ≤ 15303736087 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00164 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00165 n (by omega) (by omega)
        else
          if h_15370745197 : n ≤ 15370745197 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00166 n (by omega) (by omega)
          else
            if h_15404364671 : n ≤ 15404364671 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00167 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00168 n (by omega) (by omega)
      else
        if h_15539612969 : n ≤ 15539612969 then
          if h_15471834269 : n ≤ 15471834269 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00169 n (by omega) (by omega)
          else
            if h_15505684913 : n ≤ 15505684913 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00170 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00171 n (by omega) (by omega)
        else
          if h_15607702081 : n ≤ 15607702081 then
            if h_15573618629 : n ≤ 15573618629 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00172 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00173 n (by omega) (by omega)
          else
            if h_15641863463 : n ≤ 15641863463 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00174 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00175 n (by omega) (by omega)
  else
    if h_16093141637 : n ≤ 16093141637 then
      if h_15883191829 : n ≤ 15883191829 then
        if h_15779292329 : n ≤ 15779292329 then
          if h_15710420861 : n ≤ 15710420861 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00176 n (by omega) (by omega)
          else
            if h_15744817169 : n ≤ 15744817169 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00177 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00178 n (by omega) (by omega)
        else
          if h_15813846343 : n ≤ 15813846343 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00179 n (by omega) (by omega)
          else
            if h_15848479469 : n ≤ 15848479469 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00180 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00181 n (by omega) (by omega)
      else
        if h_15987806641 : n ≤ 15987806641 then
          if h_15917983717 : n ≤ 15917983717 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00182 n (by omega) (by omega)
          else
            if h_15952855241 : n ≤ 15952855241 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00183 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00184 n (by omega) (by omega)
        else
          if h_16022838017 : n ≤ 16022838017 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00185 n (by omega) (by omega)
          else
            if h_16057949597 : n ≤ 16057949597 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00186 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00187 n (by omega) (by omega)
    else
      if h_16305993689 : n ≤ 16305993689 then
        if h_16199202223 : n ≤ 16199202223 then
          if h_16128414287 : n ≤ 16128414287 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00188 n (by omega) (by omega)
          else
            if h_16163767777 : n ≤ 16163767777 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00189 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00190 n (by omega) (by omega)
        else
          if h_16234717921 : n ≤ 16234717921 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00191 n (by omega) (by omega)
          else
            if h_16270315013 : n ≤ 16270315013 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00192 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00193 n (by omega) (by omega)
      else
        if h_16413521077 : n ≤ 16413521077 then
          if h_16341754139 : n ≤ 16341754139 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00194 n (by omega) (by omega)
          else
            if h_16377596549 : n ≤ 16377596549 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00195 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00196 n (by omega) (by omega)
        else
          if h_16485617429 : n ≤ 16485617429 then
            if h_16449527993 : n ≤ 16449527993 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00197 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00198 n (by omega) (by omega)
          else
            if h_16521789601 : n ≤ 16521789601 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00199 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00200 n (by omega) (by omega)
