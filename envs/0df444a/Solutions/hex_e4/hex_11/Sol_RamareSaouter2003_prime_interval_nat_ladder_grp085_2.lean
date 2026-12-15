-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp085
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:13:32.185846+00:00
-- url     : https://prove2.me/submissions/226492d5-5c35-49d1-9070-137f08ff1a3f

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_b4.hex_37.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04201
import Theorems.hex_fc.hex_61.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04202
import Theorems.hex_9f.hex_e6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04203
import Theorems.hex_5a.hex_75.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04204
import Theorems.hex_72.hex_53.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04205
import Theorems.hex_32.hex_db.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04206
import Theorems.hex_e4.hex_ff.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04207
import Theorems.hex_85.hex_95.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04208
import Theorems.hex_4b.hex_31.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04209
import Theorems.hex_d3.hex_e3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04210
import Theorems.hex_97.hex_09.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04211
import Theorems.hex_90.hex_63.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04212
import Theorems.hex_4d.hex_e8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04213
import Theorems.hex_d4.hex_46.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04214
import Theorems.hex_65.hex_bd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04215
import Theorems.hex_dd.hex_30.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04216
import Theorems.hex_31.hex_c8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04217
import Theorems.hex_f6.hex_fd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04218
import Theorems.hex_04.hex_74.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04219
import Theorems.hex_60.hex_ba.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04220
import Theorems.hex_64.hex_f9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04221
import Theorems.hex_c9.hex_17.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04222
import Theorems.hex_3c.hex_b5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04223
import Theorems.hex_fe.hex_3a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04224
import Theorems.hex_24.hex_6f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04225
import Theorems.hex_0e.hex_06.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04226
import Theorems.hex_9f.hex_84.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04227
import Theorems.hex_ee.hex_31.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04228
import Theorems.hex_29.hex_e8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04229
import Theorems.hex_7c.hex_df.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04230
import Theorems.hex_ee.hex_91.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04231
import Theorems.hex_cc.hex_93.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04232
import Theorems.hex_b6.hex_0a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04233
import Theorems.hex_0b.hex_9e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04234
import Theorems.hex_c4.hex_e3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04235
import Theorems.hex_24.hex_30.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04236
import Theorems.hex_20.hex_49.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04237
import Theorems.hex_4b.hex_53.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04238
import Theorems.hex_d5.hex_3b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04239
import Theorems.hex_e4.hex_e1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04240
import Theorems.hex_db.hex_7d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04241
import Theorems.hex_90.hex_80.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04242
import Theorems.hex_76.hex_ea.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04243
import Theorems.hex_12.hex_f7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04244
import Theorems.hex_2d.hex_b0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04245
import Theorems.hex_a6.hex_26.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04246
import Theorems.hex_d5.hex_dd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04247
import Theorems.hex_3f.hex_3b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04248
import Theorems.hex_54.hex_1a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04249
import Theorems.hex_c2.hex_a4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04250

theorem solution (n : Nat)
    (hn : 324415616742421 < n) (hupper : n <= 373647047298709) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_348160487597353 : n ≤ 348160487597353 then
    if h_335603134842271 : n ≤ 335603134842271 then
      if h_329961927200303 : n ≤ 329961927200303 then
        if h_327178356916129 : n ≤ 327178356916129 then
          if h_325333774467313 : n ≤ 325333774467313 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04201 n (by omega) (by omega)
          else
            if h_326254853756891 : n ≤ 326254853756891 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04202 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04203 n (by omega) (by omega)
        else
          if h_328104542198201 : n ≤ 328104542198201 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04204 n (by omega) (by omega)
          else
            if h_329032652152459 : n ≤ 329032652152459 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04205 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04206 n (by omega) (by omega)
      else
        if h_332770170136121 : n ≤ 332770170136121 then
          if h_330895826095909 : n ≤ 330895826095909 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04207 n (by omega) (by omega)
          else
            if h_331831844350309 : n ≤ 331831844350309 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04208 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04209 n (by omega) (by omega)
        else
          if h_333712268789651 : n ≤ 333712268789651 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04210 n (by omega) (by omega)
          else
            if h_334656502991257 : n ≤ 334656502991257 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04211 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04212 n (by omega) (by omega)
    else
      if h_341341372797833 : n ≤ 341341372797833 then
        if h_338460948320479 : n ≤ 338460948320479 then
          if h_336553048207979 : n ≤ 336553048207979 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04213 n (by omega) (by omega)
          else
            if h_337505809826993 : n ≤ 337505809826993 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04214 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04215 n (by omega) (by omega)
        else
          if h_339417878876449 : n ≤ 339417878876449 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04216 n (by omega) (by omega)
          else
            if h_340377857661931 : n ≤ 340377857661931 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04217 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04218 n (by omega) (by omega)
      else
        if h_344247099914819 : n ≤ 344247099914819 then
          if h_342306913516079 : n ≤ 342306913516079 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04219 n (by omega) (by omega)
          else
            if h_343275561685409 : n ≤ 343275561685409 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04220 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04221 n (by omega) (by omega)
        else
          if h_346198536740653 : n ≤ 346198536740653 then
            if h_345221310905201 : n ≤ 345221310905201 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04222 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04223 n (by omega) (by omega)
          else
            if h_347177663220931 : n ≤ 347177663220931 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04224 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04225 n (by omega) (by omega)
  else
    if h_360169840580051 : n ≤ 360169840580051 then
      if h_354115133523631 : n ≤ 354115133523631 then
        if h_351125015870767 : n ≤ 351125015870767 then
          if h_349146234458927 : n ≤ 349146234458927 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04226 n (by omega) (by omega)
          else
            if h_350134570877501 : n ≤ 350134570877501 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04227 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04228 n (by omega) (by omega)
        else
          if h_352118812571753 : n ≤ 352118812571753 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04229 n (by omega) (by omega)
          else
            if h_353115516786029 : n ≤ 353115516786029 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04230 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04231 n (by omega) (by omega)
      else
        if h_357128475211019 : n ≤ 357128475211019 then
          if h_355116013864951 : n ≤ 355116013864951 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04232 n (by omega) (by omega)
          else
            if h_356120269037111 : n ≤ 356120269037111 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04233 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04234 n (by omega) (by omega)
        else
          if h_358139580419681 : n ≤ 358139580419681 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04235 n (by omega) (by omega)
          else
            if h_359153064838727 : n ≤ 359153064838727 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04236 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04237 n (by omega) (by omega)
    else
      if h_366330186786481 : n ≤ 366330186786481 then
        if h_363237023164199 : n ≤ 363237023164199 then
          if h_361189345243399 : n ≤ 361189345243399 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04238 n (by omega) (by omega)
          else
            if h_362211661496221 : n ≤ 362211661496221 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04239 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04240 n (by omega) (by omega)
        else
          if h_364265436646313 : n ≤ 364265436646313 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04241 n (by omega) (by omega)
          else
            if h_365296145297359 : n ≤ 365296145297359 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04242 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04243 n (by omega) (by omega)
      else
        if h_369446421091621 : n ≤ 369446421091621 then
          if h_367364921716213 : n ≤ 367364921716213 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04244 n (by omega) (by omega)
          else
            if h_368404956363439 : n ≤ 368404956363439 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04245 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04246 n (by omega) (by omega)
        else
          if h_371541009448291 : n ≤ 371541009448291 then
            if h_370492359467029 : n ≤ 370492359467029 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04247 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04248 n (by omega) (by omega)
          else
            if h_372592454438423 : n ≤ 372592454438423 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04249 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04250 n (by omega) (by omega)
