-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp125
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:15:33.79143+00:00
-- url     : https://prove2.me/submissions/71389c58-8972-4c4b-a02a-8daedbd59253

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_24.hex_d7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06201
import Theorems.hex_78.hex_82.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06202
import Theorems.hex_ab.hex_d0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06203
import Theorems.hex_a1.hex_3d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06204
import Theorems.hex_62.hex_b6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06205
import Theorems.hex_7f.hex_dc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06206
import Theorems.hex_29.hex_e3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06207
import Theorems.hex_71.hex_a1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06208
import Theorems.hex_a9.hex_c9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06209
import Theorems.hex_fe.hex_56.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06210
import Theorems.hex_87.hex_b4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06211
import Theorems.hex_6b.hex_21.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06212
import Theorems.hex_28.hex_13.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06213
import Theorems.hex_e2.hex_c9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06214
import Theorems.hex_9f.hex_60.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06215
import Theorems.hex_7e.hex_67.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06216
import Theorems.hex_ff.hex_7e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06217
import Theorems.hex_56.hex_82.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06218
import Theorems.hex_da.hex_93.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06219
import Theorems.hex_41.hex_59.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06220
import Theorems.hex_1a.hex_08.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06221
import Theorems.hex_a6.hex_50.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06222
import Theorems.hex_c6.hex_36.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06223
import Theorems.hex_4d.hex_06.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06224
import Theorems.hex_0a.hex_55.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06225
import Theorems.hex_8c.hex_4b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06226
import Theorems.hex_76.hex_ba.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06227
import Theorems.hex_ed.hex_9d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06228
import Theorems.hex_81.hex_75.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06229
import Theorems.hex_32.hex_73.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06230
import Theorems.hex_ba.hex_2b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06231
import Theorems.hex_5b.hex_5e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06232
import Theorems.hex_7b.hex_ed.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06233
import Theorems.hex_e9.hex_db.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06234
import Theorems.hex_34.hex_c5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06235
import Theorems.hex_75.hex_fe.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06236
import Theorems.hex_85.hex_32.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06237
import Theorems.hex_8c.hex_b4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06238
import Theorems.hex_f4.hex_96.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06239
import Theorems.hex_ce.hex_a5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06240
import Theorems.hex_cf.hex_33.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06241
import Theorems.hex_57.hex_6c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06242
import Theorems.hex_27.hex_b5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06243
import Theorems.hex_ac.hex_9a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06244
import Theorems.hex_ed.hex_95.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06245
import Theorems.hex_f3.hex_51.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06246
import Theorems.hex_6e.hex_43.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06247
import Theorems.hex_8c.hex_30.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06248
import Theorems.hex_b8.hex_6f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06249
import Theorems.hex_7e.hex_23.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06250

theorem solution (n : Nat)
    (hn : 92548121498906519 < n) (hupper : n <= 106600483443424039) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_99326074659000479 : n ≤ 99326074659000479 then
    if h_95741824235603173 : n ≤ 95741824235603173 then
      if h_94131432457775179 : n ≤ 94131432457775179 then
        if h_93336430575677843 : n ≤ 93336430575677843 then
          if h_92810149488179569 : n ≤ 92810149488179569 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06201 n (by omega) (by omega)
          else
            if h_93072921883394863 : n ≤ 93072921883394863 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06202 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06203 n (by omega) (by omega)
        else
          if h_93600686201586449 : n ≤ 93600686201586449 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06204 n (by omega) (by omega)
          else
            if h_93865675687252169 : n ≤ 93865675687252169 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06205 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06206 n (by omega) (by omega)
      else
        if h_94933217121244331 : n ≤ 94933217121244331 then
          if h_94397939726900881 : n ≤ 94397939726900881 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06207 n (by omega) (by omega)
          else
            if h_94665208974255583 : n ≤ 94665208974255583 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06208 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06209 n (by omega) (by omega)
        else
          if h_95201993543535917 : n ≤ 95201993543535917 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06210 n (by omega) (by omega)
          else
            if h_95471517553728499 : n ≤ 95471517553728499 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06211 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06212 n (by omega) (by omega)
    else
      if h_97379711356031173 : n ≤ 97379711356031173 then
        if h_96557285318401319 : n ≤ 96557285318401319 then
          if h_96012866832572771 : n ≤ 96012866832572771 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06213 n (by omega) (by omega)
          else
            if h_96284693478795427 : n ≤ 96284693478795427 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06214 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06215 n (by omega) (by omega)
        else
          if h_96830665171755661 : n ≤ 96830665171755661 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06216 n (by omega) (by omega)
          else
            if h_97104792926807423 : n ≤ 97104792926807423 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06217 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06218 n (by omega) (by omega)
      else
        if h_98209115496321769 : n ≤ 98209115496321769 then
          if h_97655422164306691 : n ≤ 97655422164306691 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06219 n (by omega) (by omega)
          else
            if h_97931848767798277 : n ≤ 97931848767798277 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06220 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06221 n (by omega) (by omega)
        else
          if h_98766016466324021 : n ≤ 98766016466324021 then
            if h_98487175216616803 : n ≤ 98487175216616803 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06222 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06223 n (by omega) (by omega)
          else
            if h_99045652185527023 : n ≤ 99045652185527023 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06224 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06225 n (by omega) (by omega)
  else
    if h_102753686259879397 : n ≤ 102753686259879397 then
      if h_101025345345185939 : n ≤ 101025345345185939 then
        if h_100172092318629979 : n ≤ 100172092318629979 then
          if h_99607270358058259 : n ≤ 99607270358058259 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06226 n (by omega) (by omega)
          else
            if h_99889281998867071 : n ≤ 99889281998867071 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06227 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06228 n (by omega) (by omega)
        else
          if h_100455705014127721 : n ≤ 100455705014127721 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06229 n (by omega) (by omega)
          else
            if h_100740125501197759 : n ≤ 100740125501197759 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06230 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06231 n (by omega) (by omega)
      else
        if h_101885852526352033 : n ≤ 101885852526352033 then
          if h_101311373920999673 : n ≤ 101311373920999673 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06232 n (by omega) (by omega)
          else
            if h_101598213542369641 : n ≤ 101598213542369641 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06233 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06234 n (by omega) (by omega)
        else
          if h_102174313654457719 : n ≤ 102174313654457719 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06235 n (by omega) (by omega)
          else
            if h_102463580747417069 : n ≤ 102463580747417069 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06236 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06237 n (by omega) (by omega)
    else
      if h_104511563897117263 : n ≤ 104511563897117263 then
        if h_103628885578730387 : n ≤ 103628885578730387 then
          if h_103044605120867989 : n ≤ 103044605120867989 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06238 n (by omega) (by omega)
          else
            if h_103336313852568143 : n ≤ 103336313852568143 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06239 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06240 n (by omega) (by omega)
        else
          if h_103922261649549529 : n ≤ 103922261649549529 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06241 n (by omega) (by omega)
          else
            if h_104216496611346079 : n ≤ 104216496611346079 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06242 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06243 n (by omega) (by omega)
      else
        if h_105401744248515277 : n ≤ 105401744248515277 then
          if h_104807465270811047 : n ≤ 104807465270811047 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06244 n (by omega) (by omega)
          else
            if h_105104194060312079 : n ≤ 105104194060312079 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06245 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06246 n (by omega) (by omega)
        else
          if h_105999423666849287 : n ≤ 105999423666849287 then
            if h_105700164982474483 : n ≤ 105700164982474483 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06247 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06248 n (by omega) (by omega)
          else
            if h_106299519439723013 : n ≤ 106299519439723013 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06249 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06250 n (by omega) (by omega)
