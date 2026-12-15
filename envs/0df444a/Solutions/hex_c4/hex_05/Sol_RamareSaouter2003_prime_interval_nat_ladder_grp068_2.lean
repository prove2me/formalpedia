-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp068
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:13:34.127236+00:00
-- url     : https://prove2.me/submissions/921713a8-1efe-45d6-afcf-d94be7fee553

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_97.hex_2f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03351
import Theorems.hex_5a.hex_2d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03352
import Theorems.hex_1a.hex_09.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03353
import Theorems.hex_b3.hex_75.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03354
import Theorems.hex_d1.hex_ef.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03355
import Theorems.hex_8c.hex_72.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03356
import Theorems.hex_c1.hex_7e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03357
import Theorems.hex_88.hex_4f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03358
import Theorems.hex_7a.hex_b8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03359
import Theorems.hex_c8.hex_1a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03360
import Theorems.hex_f0.hex_50.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03361
import Theorems.hex_c5.hex_a4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03362
import Theorems.hex_21.hex_47.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03363
import Theorems.hex_07.hex_48.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03364
import Theorems.hex_02.hex_ae.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03365
import Theorems.hex_24.hex_fe.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03366
import Theorems.hex_30.hex_fd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03367
import Theorems.hex_f7.hex_e1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03368
import Theorems.hex_db.hex_d5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03369
import Theorems.hex_19.hex_02.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03370
import Theorems.hex_f8.hex_5e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03371
import Theorems.hex_5a.hex_68.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03372
import Theorems.hex_e2.hex_fa.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03373
import Theorems.hex_75.hex_5b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03374
import Theorems.hex_9a.hex_cb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03375
import Theorems.hex_e6.hex_e7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03376
import Theorems.hex_ed.hex_5b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03377
import Theorems.hex_b2.hex_12.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03378
import Theorems.hex_e3.hex_72.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03379
import Theorems.hex_be.hex_85.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03380
import Theorems.hex_19.hex_3a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03381
import Theorems.hex_a2.hex_7a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03382
import Theorems.hex_7b.hex_e7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03383
import Theorems.hex_7d.hex_e0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03384
import Theorems.hex_da.hex_d2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03385
import Theorems.hex_85.hex_1a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03386
import Theorems.hex_63.hex_60.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03387
import Theorems.hex_11.hex_49.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03388
import Theorems.hex_34.hex_a9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03389
import Theorems.hex_a5.hex_b8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03390
import Theorems.hex_38.hex_2c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03391
import Theorems.hex_f9.hex_f1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03392
import Theorems.hex_82.hex_de.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03393
import Theorems.hex_00.hex_3b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03394
import Theorems.hex_a0.hex_46.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03395
import Theorems.hex_22.hex_7d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03396
import Theorems.hex_aa.hex_73.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03397
import Theorems.hex_2b.hex_72.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03398
import Theorems.hex_ef.hex_5a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03399
import Theorems.hex_eb.hex_05.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03400

theorem solution (n : Nat)
    (hn : 36042222348907 < n) (hupper : n <= 40783396349303) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_38339591017181 : n ≤ 38339591017181 then
    if h_37127251537309 : n ≤ 37127251537309 then
      if h_36580714251013 : n ≤ 36580714251013 then
        if h_36310470070111 : n ≤ 36310470070111 then
          if h_36131417339839 : n ≤ 36131417339839 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03351 n (by omega) (by omega)
          else
            if h_36220833064811 : n ≤ 36220833064811 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03352 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03353 n (by omega) (by omega)
        else
          if h_36400328903417 : n ≤ 36400328903417 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03354 n (by omega) (by omega)
          else
            if h_36490410113569 : n ≤ 36490410113569 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03355 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03356 n (by omega) (by omega)
      else
        if h_36852969750097 : n ≤ 36852969750097 then
          if h_36671241867319 : n ≤ 36671241867319 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03357 n (by omega) (by omega)
          else
            if h_36761993515631 : n ≤ 36761993515631 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03358 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03359 n (by omega) (by omega)
        else
          if h_36944171126983 : n ≤ 36944171126983 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03360 n (by omega) (by omega)
          else
            if h_37035598203193 : n ≤ 37035598203193 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03361 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03362 n (by omega) (by omega)
    else
      if h_37681954410407 : n ≤ 37681954410407 then
        if h_37403574692863 : n ≤ 37403574692863 then
          if h_37219131689101 : n ≤ 37219131689101 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03363 n (by omega) (by omega)
          else
            if h_37311239219963 : n ≤ 37311239219963 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03364 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03365 n (by omega) (by omega)
        else
          if h_37496138671577 : n ≤ 37496138671577 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03366 n (by omega) (by omega)
          else
            if h_37588931721857 : n ≤ 37588931721857 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03367 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03368 n (by omega) (by omega)
      else
        if h_37962405995963 : n ≤ 37962405995963 then
          if h_37775207305597 : n ≤ 37775207305597 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03369 n (by omega) (by omega)
          else
            if h_37868690977087 : n ≤ 37868690977087 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03370 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03371 n (by omega) (by omega)
        else
          if h_38150532367231 : n ≤ 38150532367231 then
            if h_38056352934781 : n ≤ 38056352934781 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03372 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03373 n (by omega) (by omega)
          else
            if h_38244944869213 : n ≤ 38244944869213 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03374 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03375 n (by omega) (by omega)
  else
    if h_39493781092321 : n ≤ 39493781092321 then
      if h_38912406952087 : n ≤ 38912406952087 then
        if h_38624937126617 : n ≤ 38624937126617 then
          if h_38434471389469 : n ≤ 38434471389469 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03376 n (by omega) (by omega)
          else
            if h_38529586565567 : n ≤ 38529586565567 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03377 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03378 n (by omega) (by omega)
        else
          if h_38720523655211 : n ≤ 38720523655211 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03379 n (by omega) (by omega)
          else
            if h_38816346735289 : n ≤ 38816346735289 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03380 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03381 n (by omega) (by omega)
      else
        if h_39202016299493 : n ≤ 39202016299493 then
          if h_39008704892701 : n ≤ 39008704892701 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03382 n (by omega) (by omega)
          else
            if h_39105241145233 : n ≤ 39105241145233 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03383 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03384 n (by omega) (by omega)
        else
          if h_39299030946673 : n ≤ 39299030946673 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03385 n (by omega) (by omega)
          else
            if h_39396285679537 : n ≤ 39396285679537 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03386 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03387 n (by omega) (by omega)
    else
      if h_40083841302181 : n ≤ 40083841302181 then
        if h_39787717372723 : n ≤ 39787717372723 then
          if h_39591517780487 : n ≤ 39591517780487 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03388 n (by omega) (by omega)
          else
            if h_39689496341023 : n ≤ 39689496341023 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03389 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03390 n (by omega) (by omega)
        else
          if h_39886181475307 : n ≤ 39886181475307 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03391 n (by omega) (by omega)
          else
            if h_39984889250923 : n ≤ 39984889250923 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03392 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03393 n (by omega) (by omega)
      else
        if h_40382169162901 : n ≤ 40382169162901 then
          if h_40183038233699 : n ≤ 40183038233699 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03394 n (by omega) (by omega)
          else
            if h_40282480651429 : n ≤ 40282480651429 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03395 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03396 n (by omega) (by omega)
        else
          if h_40582286904647 : n ≤ 40582286904647 then
            if h_40482104377087 : n ≤ 40482104377087 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03397 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03398 n (by omega) (by omega)
          else
            if h_40682717357551 : n ≤ 40682717357551 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03399 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03400 n (by omega) (by omega)
