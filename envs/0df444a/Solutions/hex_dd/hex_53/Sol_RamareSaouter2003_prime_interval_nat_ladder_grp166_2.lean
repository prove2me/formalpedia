-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp166
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:15:00.063558+00:00
-- url     : https://prove2.me/submissions/b662323d-c23d-43c4-b0a2-52f697511b1d

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_52.hex_40.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08228
import Theorems.hex_b1.hex_9e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08229
import Theorems.hex_cb.hex_e5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08230
import Theorems.hex_71.hex_33.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08231
import Theorems.hex_6a.hex_17.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08232
import Theorems.hex_1f.hex_e0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08233
import Theorems.hex_39.hex_2a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08234
import Theorems.hex_ac.hex_38.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08235
import Theorems.hex_1d.hex_cc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08236
import Theorems.hex_41.hex_72.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08237
import Theorems.hex_b2.hex_41.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08238
import Theorems.hex_05.hex_e0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08239
import Theorems.hex_68.hex_39.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08240
import Theorems.hex_9a.hex_6d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08241
import Theorems.hex_38.hex_29.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08242
import Theorems.hex_7e.hex_f1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08243
import Theorems.hex_a0.hex_49.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08244
import Theorems.hex_18.hex_43.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08245
import Theorems.hex_95.hex_1d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08246
import Theorems.hex_53.hex_28.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08247
import Theorems.hex_25.hex_4a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08248
import Theorems.hex_b8.hex_02.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08249
import Theorems.hex_bd.hex_bd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08250
import Theorems.hex_7a.hex_b9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08251
import Theorems.hex_6c.hex_36.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08252
import Theorems.hex_e9.hex_87.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08253
import Theorems.hex_34.hex_2b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08254
import Theorems.hex_95.hex_ef.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08255
import Theorems.hex_d1.hex_4e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08256
import Theorems.hex_cd.hex_07.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08257
import Theorems.hex_c5.hex_56.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08258
import Theorems.hex_29.hex_87.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08259
import Theorems.hex_f7.hex_a5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08260
import Theorems.hex_b5.hex_b2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08261
import Theorems.hex_d3.hex_0a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08262
import Theorems.hex_d8.hex_e3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08263
import Theorems.hex_ab.hex_78.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08264
import Theorems.hex_0d.hex_6e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08265
import Theorems.hex_e9.hex_a4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08266
import Theorems.hex_46.hex_04.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08267
import Theorems.hex_10.hex_d0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08268
import Theorems.hex_4d.hex_6a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08269
import Theorems.hex_40.hex_a0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08270
import Theorems.hex_0a.hex_88.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08271
import Theorems.hex_85.hex_5a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08272
import Theorems.hex_b3.hex_c3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08273
import Theorems.hex_ee.hex_8c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08274
import Theorems.hex_68.hex_b9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08275
import Theorems.hex_b2.hex_1f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08276

theorem solution (n : Nat)
    (hn : 26882311053914850133 < n) (hupper : n <= 30299003920194604927) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_28504751089404134399 : n ≤ 28504751089404134399 then
    if h_27681647049976368833 : n ≤ 27681647049976368833 then
      if h_27279051834621910273 : n ≤ 27279051834621910273 then
        if h_27079954893869532133 : n ≤ 27079954893869532133 then
          if h_26948031649233508711 : n ≤ 26948031649233508711 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08228 n (by omega) (by omega)
          else
            if h_27013912927425032683 : n ≤ 27013912927425032683 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08229 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08230 n (by omega) (by omega)
        else
          if h_27146158706657057891 : n ≤ 27146158706657057891 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08231 n (by omega) (by omega)
          else
            if h_27212524202288191469 : n ≤ 27212524202288191469 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08232 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08233 n (by omega) (by omega)
      else
        if h_27479612440243052527 : n ≤ 27479612440243052527 then
          if h_27345742003831345037 : n ≤ 27345742003831345037 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08234 n (by omega) (by omega)
          else
            if h_27412595512281703033 : n ≤ 27412595512281703033 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08235 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08236 n (by omega) (by omega)
        else
          if h_27546792506037507071 : n ≤ 27546792506037507071 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08237 n (by omega) (by omega)
          else
            if h_27614137545736712381 : n ≤ 27614137545736712381 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08238 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08239 n (by omega) (by omega)
    else
      if h_28090184277367654901 : n ≤ 28090184277367654901 then
        if h_27885167459867124413 : n ≤ 27885167459867124413 then
          if h_27749321415470955169 : n ≤ 27749321415470955169 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08240 n (by omega) (by omega)
          else
            if h_27817161556360991819 : n ≤ 27817161556360991819 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08241 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08242 n (by omega) (by omega)
        else
          if h_27953339757179896201 : n ≤ 27953339757179896201 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08243 n (by omega) (by omega)
          else
            if h_28021678743043794359 : n ≤ 28021678743043794359 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08244 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08245 n (by omega) (by omega)
      else
        if h_28296708643719741271 : n ≤ 28296708643719741271 then
          if h_28158857620262503583 : n ≤ 28158857620262503583 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08246 n (by omega) (by omega)
          else
            if h_28227698919821419757 : n ≤ 28227698919821419757 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08247 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08248 n (by omega) (by omega)
        else
          if h_28365886866662883911 : n ≤ 28365886866662883911 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08249 n (by omega) (by omega)
          else
            if h_28435234280782969603 : n ≤ 28435234280782969603 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08250 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08251 n (by omega) (by omega)
  else
    if h_29352329368012762843 : n ≤ 29352329368012762843 then
      if h_28925436206231189263 : n ≤ 28925436206231189263 then
        if h_28714323536888791261 : n ≤ 28714323536888791261 then
          if h_28574438126674727123 : n ≤ 28574438126674727123 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08252 n (by omega) (by omega)
          else
            if h_28644295555126805263 : n ≤ 28644295555126805263 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08253 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08254 n (by omega) (by omega)
        else
          if h_28784522609150254747 : n ≤ 28784522609150254747 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08255 n (by omega) (by omega)
          else
            if h_28854893505109758287 : n ≤ 28854893505109758287 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08256 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08257 n (by omega) (by omega)
      else
        if h_29138100388269164063 : n ≤ 29138100388269164063 then
          if h_28996151629608908209 : n ≤ 28996151629608908209 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08258 n (by omega) (by omega)
          else
            if h_29067039962792056273 : n ≤ 29067039962792056273 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08259 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08260 n (by omega) (by omega)
        else
          if h_29209335848980807357 : n ≤ 29209335848980807357 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08261 n (by omega) (by omega)
          else
            if h_29280745463474841263 : n ≤ 29280745463474841263 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08262 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08263 n (by omega) (by omega)
    else
      if h_29785523491525632349 : n ≤ 29785523491525632349 then
        if h_29568133338108854549 : n ≤ 29568133338108854549 then
          if h_29424088531903710179 : n ≤ 29424088531903710179 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08264 n (by omega) (by omega)
          else
            if h_29496023103755818367 : n ≤ 29496023103755818367 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08265 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08266 n (by omega) (by omega)
        else
          if h_29640419896826981621 : n ≤ 29640419896826981621 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08267 n (by omega) (by omega)
          else
            if h_29712883373121522569 : n ≤ 29712883373121522569 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08268 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08269 n (by omega) (by omega)
      else
        if h_30004512388881891031 : n ≤ 30004512388881891031 then
          if h_29858341591879119533 : n ≤ 29858341591879119533 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08270 n (by omega) (by omega)
          else
            if h_29931337738758882739 : n ≤ 29931337738758882739 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08271 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08272 n (by omega) (by omega)
        else
          if h_30151398509990116207 : n ≤ 30151398509990116207 then
            if h_30077865859299267221 : n ≤ 30077865859299267221 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08273 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08274 n (by omega) (by omega)
          else
            if h_30225111230054480669 : n ≤ 30225111230054480669 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08275 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08276 n (by omega) (by omega)
