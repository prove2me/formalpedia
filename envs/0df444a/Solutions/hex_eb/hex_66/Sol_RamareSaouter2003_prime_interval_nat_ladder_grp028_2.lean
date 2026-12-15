-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp028
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:14:26.178127+00:00
-- url     : https://prove2.me/submissions/806c003f-da3a-4c7e-9cff-de1394a05c1d

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_e2.hex_8b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01351
import Theorems.hex_37.hex_d7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01352
import Theorems.hex_ee.hex_61.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01353
import Theorems.hex_d9.hex_a6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01354
import Theorems.hex_16.hex_eb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01355
import Theorems.hex_89.hex_08.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01356
import Theorems.hex_44.hex_33.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01357
import Theorems.hex_26.hex_7b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01358
import Theorems.hex_8c.hex_64.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01359
import Theorems.hex_11.hex_0a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01360
import Theorems.hex_24.hex_75.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01361
import Theorems.hex_ec.hex_7e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01362
import Theorems.hex_aa.hex_7d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01363
import Theorems.hex_89.hex_7e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01364
import Theorems.hex_6c.hex_f8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01365
import Theorems.hex_c9.hex_d7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01366
import Theorems.hex_97.hex_64.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01367
import Theorems.hex_43.hex_9d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01368
import Theorems.hex_67.hex_d1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01369
import Theorems.hex_fa.hex_01.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01370
import Theorems.hex_a2.hex_14.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01371
import Theorems.hex_28.hex_ba.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01372
import Theorems.hex_80.hex_bb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01373
import Theorems.hex_b0.hex_ae.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01374
import Theorems.hex_6c.hex_fc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01375
import Theorems.hex_a6.hex_1a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01376
import Theorems.hex_b9.hex_b5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01377
import Theorems.hex_98.hex_e4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01378
import Theorems.hex_6c.hex_33.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01379
import Theorems.hex_9c.hex_75.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01380
import Theorems.hex_62.hex_32.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01381
import Theorems.hex_f8.hex_c6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01382
import Theorems.hex_c5.hex_12.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01383
import Theorems.hex_ed.hex_3b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01384
import Theorems.hex_04.hex_9c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01385
import Theorems.hex_84.hex_34.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01386
import Theorems.hex_cd.hex_ea.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01387
import Theorems.hex_24.hex_5d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01388
import Theorems.hex_90.hex_3d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01389
import Theorems.hex_66.hex_26.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01390
import Theorems.hex_7c.hex_0a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01391
import Theorems.hex_70.hex_e1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01392
import Theorems.hex_ab.hex_63.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01393
import Theorems.hex_6a.hex_0f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01394
import Theorems.hex_5b.hex_9c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01395
import Theorems.hex_ad.hex_46.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01396
import Theorems.hex_66.hex_8f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01397
import Theorems.hex_4b.hex_36.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01398
import Theorems.hex_60.hex_3d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01399
import Theorems.hex_47.hex_8a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01400

theorem solution (n : Nat)
    (hn : 242864356649 < n) (hupper : n <= 275326001903) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_258581578919 : n ≤ 258581578919 then
    if h_250284542887 : n ≤ 250284542887 then
      if h_246546277157 : n ≤ 246546277157 then
        if h_244698327571 : n ≤ 244698327571 then
          if h_243474133571 : n ≤ 243474133571 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01351 n (by omega) (by omega)
          else
            if h_244085455973 : n ≤ 244085455973 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01352 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01353 n (by omega) (by omega)
        else
          if h_245312752337 : n ≤ 245312752337 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01354 n (by omega) (by omega)
          else
            if h_245928734243 : n ≤ 245928734243 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01355 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01356 n (by omega) (by omega)
      else
        if h_248408312857 : n ≤ 248408312857 then
          if h_247165385303 : n ≤ 247165385303 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01357 n (by omega) (by omega)
          else
            if h_247786062463 : n ≤ 247786062463 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01358 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01359 n (by omega) (by omega)
        else
          if h_249032140321 : n ≤ 249032140321 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01360 n (by omega) (by omega)
          else
            if h_249657548977 : n ≤ 249657548977 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01361 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01362 n (by omega) (by omega)
    else
      if h_254080023919 : n ≤ 254080023919 then
        if h_252175076513 : n ≤ 252175076513 then
          if h_250913126089 : n ≤ 250913126089 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01363 n (by omega) (by omega)
          else
            if h_251543302499 : n ≤ 251543302499 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01364 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01365 n (by omega) (by omega)
        else
          if h_252808451957 : n ≤ 252808451957 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01366 n (by omega) (by omega)
          else
            if h_253443433073 : n ≤ 253443433073 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01367 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01368 n (by omega) (by omega)
      else
        if h_255999495889 : n ≤ 255999495889 then
          if h_254718228577 : n ≤ 254718228577 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01369 n (by omega) (by omega)
          else
            if h_255358051177 : n ≤ 255358051177 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01370 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01371 n (by omega) (by omega)
        else
          if h_257287268197 : n ≤ 257287268197 then
            if h_256642566827 : n ≤ 256642566827 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01372 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01373 n (by omega) (by omega)
          else
            if h_257933604179 : n ≤ 257933604179 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01374 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01375 n (by omega) (by omega)
  else
    if h_266486636137 : n ≤ 266486636137 then
      if h_262504076717 : n ≤ 262504076717 then
        if h_260535377549 : n ≤ 260535377549 then
          if h_259231196617 : n ≤ 259231196617 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01376 n (by omega) (by omega)
          else
            if h_259882461343 : n ≤ 259882461343 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01377 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01378 n (by omega) (by omega)
        else
          if h_261189949357 : n ≤ 261189949357 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01379 n (by omega) (by omega)
          else
            if h_261846180977 : n ≤ 261846180977 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01380 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01381 n (by omega) (by omega)
      else
        if h_264487790981 : n ≤ 264487790981 then
          if h_263163640783 : n ≤ 263163640783 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01382 n (by omega) (by omega)
          else
            if h_263824877413 : n ≤ 263824877413 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01383 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01384 n (by omega) (by omega)
        else
          if h_265152385787 : n ≤ 265152385787 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01385 n (by omega) (by omega)
          else
            if h_265818666077 : n ≤ 265818666077 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01386 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01387 n (by omega) (by omega)
    else
      if h_270530185279 : n ≤ 270530185279 then
        if h_268500728437 : n ≤ 268500728437 then
          if h_267156300319 : n ≤ 267156300319 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01388 n (by omega) (by omega)
          else
            if h_267827662957 : n ≤ 267827662957 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01389 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01390 n (by omega) (by omega)
        else
          if h_269175501053 : n ≤ 269175501053 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01391 n (by omega) (by omega)
          else
            if h_269851985243 : n ≤ 269851985243 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01392 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01393 n (by omega) (by omega)
      else
        if h_272575124999 : n ≤ 272575124999 then
          if h_271210105667 : n ≤ 271210105667 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01394 n (by omega) (by omega)
          else
            if h_271891750769 : n ≤ 271891750769 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01395 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01396 n (by omega) (by omega)
        else
          if h_273947078569 : n ≤ 273947078569 then
            if h_273260232811 : n ≤ 273260232811 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01397 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01398 n (by omega) (by omega)
          else
            if h_274635666797 : n ≤ 274635666797 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01399 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01400 n (by omega) (by omega)
