-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp165
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:15:00.123089+00:00
-- url     : https://prove2.me/submissions/606bbd98-81b1-405b-9db4-0308496e29a1

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_22.hex_f0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08179
import Theorems.hex_6d.hex_7e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08180
import Theorems.hex_a2.hex_3c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08181
import Theorems.hex_34.hex_e4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08182
import Theorems.hex_d2.hex_c0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08183
import Theorems.hex_bc.hex_23.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08184
import Theorems.hex_91.hex_55.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08185
import Theorems.hex_17.hex_ce.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08186
import Theorems.hex_e3.hex_e4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08187
import Theorems.hex_60.hex_fa.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08188
import Theorems.hex_df.hex_68.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08189
import Theorems.hex_d4.hex_eb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08190
import Theorems.hex_d6.hex_b5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08191
import Theorems.hex_99.hex_89.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08192
import Theorems.hex_3f.hex_04.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08193
import Theorems.hex_77.hex_3d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08194
import Theorems.hex_8f.hex_ba.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08195
import Theorems.hex_87.hex_49.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08196
import Theorems.hex_c6.hex_02.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08197
import Theorems.hex_28.hex_d6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08198
import Theorems.hex_f8.hex_c1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08199
import Theorems.hex_ef.hex_b7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08200
import Theorems.hex_b6.hex_80.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08201
import Theorems.hex_8d.hex_29.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08202
import Theorems.hex_72.hex_17.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08203
import Theorems.hex_c6.hex_a0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08204
import Theorems.hex_df.hex_b4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08205
import Theorems.hex_b7.hex_be.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08206
import Theorems.hex_c0.hex_48.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08207
import Theorems.hex_4a.hex_d6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08208
import Theorems.hex_57.hex_9b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08209
import Theorems.hex_d2.hex_a1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08210
import Theorems.hex_e1.hex_7d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08211
import Theorems.hex_8b.hex_34.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08212
import Theorems.hex_09.hex_fd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08213
import Theorems.hex_7c.hex_a1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08214
import Theorems.hex_ae.hex_a2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08215
import Theorems.hex_1b.hex_91.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08216
import Theorems.hex_da.hex_a3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08217
import Theorems.hex_40.hex_de.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08218
import Theorems.hex_56.hex_80.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08219
import Theorems.hex_4a.hex_69.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08220
import Theorems.hex_62.hex_53.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08221
import Theorems.hex_50.hex_00.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08222
import Theorems.hex_85.hex_7b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08223
import Theorems.hex_91.hex_b8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08224
import Theorems.hex_b6.hex_14.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08225
import Theorems.hex_40.hex_46.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08226
import Theorems.hex_6a.hex_c2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08227

theorem solution (n : Nat)
    (hn : 23850902211042336817 < n) (hupper : n <= 26882311053914850133) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_25290386988685136243 : n ≤ 25290386988685136243 then
    if h_24560100565927501177 : n ≤ 24560100565927501177 then
      if h_24202903926318152339 : n ≤ 24202903926318152339 then
        if h_24026258436460418779 : n ≤ 24026258436460418779 then
          if h_23909211788113809413 : n ≤ 23909211788113809413 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08179 n (by omega) (by omega)
          else
            if h_23967663883808011387 : n ≤ 23967663883808011387 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08180 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08181 n (by omega) (by omega)
        else
          if h_24084996462153258257 : n ≤ 24084996462153258257 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08182 n (by omega) (by omega)
          else
            if h_24143878281958614037 : n ≤ 24143878281958614037 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08183 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08184 n (by omega) (by omega)
      else
        if h_24380848482142410149 : n ≤ 24380848482142410149 then
          if h_24262074009888404087 : n ≤ 24262074009888404087 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08185 n (by omega) (by omega)
          else
            if h_24321388741491548983 : n ≤ 24321388741491548983 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08186 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08187 n (by omega) (by omega)
        else
          if h_24440453449946679953 : n ≤ 24440453449946679953 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08188 n (by omega) (by omega)
          else
            if h_24500203909754428841 : n ≤ 24500203909754428841 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08189 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08190 n (by omega) (by omega)
    else
      if h_24922569079283136461 : n ≤ 24922569079283136461 then
        if h_24740670930072460423 : n ≤ 24740670930072460423 then
          if h_24620143674096910651 : n ≤ 24620143674096910651 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08191 n (by omega) (by omega)
          else
            if h_24680333682432689603 : n ≤ 24680333682432689603 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08192 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08193 n (by omega) (by omega)
        else
          if h_24801155716754278007 : n ≤ 24801155716754278007 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08194 n (by omega) (by omega)
          else
            if h_24861788312809377547 : n ≤ 24861788312809377547 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08195 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08196 n (by omega) (by omega)
      else
        if h_25105804607889843419 : n ≤ 25105804607889843419 then
          if h_24983498447044929053 : n ≤ 24983498447044929053 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08197 n (by omega) (by omega)
          else
            if h_25044576848754520091 : n ≤ 25044576848754520091 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08198 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08199 n (by omega) (by omega)
        else
          if h_25167181807085135269 : n ≤ 25167181807085135269 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08200 n (by omega) (by omega)
          else
            if h_25228709353282018487 : n ≤ 25228709353282018487 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08201 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08202 n (by omega) (by omega)
  else
    if h_26042388632405942899 : n ≤ 26042388632405942899 then
      if h_25663633561915073489 : n ≤ 25663633561915073489 then
        if h_25476326934818435017 : n ≤ 25476326934818435017 then
          if h_25352215722294968077 : n ≤ 25352215722294968077 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08203 n (by omega) (by omega)
          else
            if h_25414195623472449839 : n ≤ 25414195623472449839 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08204 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08205 n (by omega) (by omega)
        else
          if h_25538609772090245293 : n ≤ 25538609772090245293 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08206 n (by omega) (by omega)
          else
            if h_25601045326608603437 : n ≤ 25601045326608603437 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08207 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08208 n (by omega) (by omega)
      else
        if h_25852317623512062937 : n ≤ 25852317623512062937 then
          if h_25726374797853309353 : n ≤ 25726374797853309353 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08209 n (by omega) (by omega)
          else
            if h_25789269216225267007 : n ≤ 25789269216225267007 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08210 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08211 n (by omega) (by omega)
        else
          if h_25915520028114836803 : n ≤ 25915520028114836803 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08212 n (by omega) (by omega)
          else
            if h_25978877028859933261 : n ≤ 25978877028859933261 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08213 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08214 n (by omega) (by omega)
    else
      if h_26426733418829301167 : n ≤ 26426733418829301167 then
        if h_26233857180479387597 : n ≤ 26233857180479387597 then
          if h_26106055786517971393 : n ≤ 26106055786517971393 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08215 n (by omega) (by omega)
          else
            if h_26169878428228872037 : n ≤ 26169878428228872037 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08216 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08217 n (by omega) (by omega)
        else
          if h_26297992186762941037 : n ≤ 26297992186762941037 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08218 n (by omega) (by omega)
          else
            if h_26362284162868341283 : n ≤ 26362284162868341283 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08219 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08220 n (by omega) (by omega)
      else
        if h_26621027788041003181 : n ≤ 26621027788041003181 then
          if h_26491340180596318507 : n ≤ 26491340180596318507 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08221 n (by omega) (by omega)
          else
            if h_26556104777273577271 : n ≤ 26556104777273577271 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08222 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08223 n (by omega) (by omega)
        else
          if h_26751350449365758201 : n ≤ 26751350449365758201 then
            if h_26686109585076461269 : n ≤ 26686109585076461269 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08224 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08225 n (by omega) (by omega)
          else
            if h_26816750785894489361 : n ≤ 26816750785894489361 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08226 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08227 n (by omega) (by omega)
