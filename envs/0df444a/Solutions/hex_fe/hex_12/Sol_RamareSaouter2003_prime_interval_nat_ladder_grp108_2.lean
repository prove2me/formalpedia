-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp108
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:15:55.383532+00:00
-- url     : https://prove2.me/submissions/67698057-c278-4b3f-b55a-d57c42c167eb

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_42.hex_26.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05351
import Theorems.hex_0a.hex_ef.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05352
import Theorems.hex_c3.hex_fd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05353
import Theorems.hex_b6.hex_e2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05354
import Theorems.hex_f1.hex_8a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05355
import Theorems.hex_51.hex_67.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05356
import Theorems.hex_26.hex_7b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05357
import Theorems.hex_54.hex_af.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05358
import Theorems.hex_6f.hex_46.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05359
import Theorems.hex_4b.hex_3a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05360
import Theorems.hex_8c.hex_fa.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05361
import Theorems.hex_67.hex_a6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05362
import Theorems.hex_9f.hex_d6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05363
import Theorems.hex_cb.hex_94.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05364
import Theorems.hex_4e.hex_f0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05365
import Theorems.hex_4c.hex_57.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05366
import Theorems.hex_11.hex_30.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05367
import Theorems.hex_28.hex_13.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05368
import Theorems.hex_3d.hex_0a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05369
import Theorems.hex_08.hex_25.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05370
import Theorems.hex_b3.hex_a2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05371
import Theorems.hex_43.hex_56.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05372
import Theorems.hex_98.hex_26.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05373
import Theorems.hex_9c.hex_83.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05374
import Theorems.hex_a9.hex_6c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05375
import Theorems.hex_64.hex_89.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05376
import Theorems.hex_5b.hex_18.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05377
import Theorems.hex_57.hex_7d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05378
import Theorems.hex_2d.hex_f8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05379
import Theorems.hex_68.hex_3f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05380
import Theorems.hex_99.hex_89.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05381
import Theorems.hex_ee.hex_db.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05382
import Theorems.hex_58.hex_61.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05383
import Theorems.hex_63.hex_24.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05384
import Theorems.hex_c2.hex_73.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05385
import Theorems.hex_e1.hex_69.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05386
import Theorems.hex_c1.hex_48.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05387
import Theorems.hex_8f.hex_ed.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05388
import Theorems.hex_e3.hex_33.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05389
import Theorems.hex_b0.hex_c1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05390
import Theorems.hex_3f.hex_22.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05391
import Theorems.hex_2f.hex_f6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05392
import Theorems.hex_cd.hex_87.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05393
import Theorems.hex_6c.hex_79.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05394
import Theorems.hex_1d.hex_35.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05395
import Theorems.hex_38.hex_23.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05396
import Theorems.hex_2f.hex_b9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05397
import Theorems.hex_4d.hex_36.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05398
import Theorems.hex_bc.hex_75.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05399
import Theorems.hex_b0.hex_a3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05400

theorem solution (n : Nat)
    (hn : 8370471890560501 < n) (hupper : n <= 9641307945289051) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_8983462157826649 : n ≤ 8983462157826649 then
    if h_8659304835537217 : n ≤ 8659304835537217 then
      if h_8513660621195243 : n ≤ 8513660621195243 then
        if h_8441762587411991 : n ≤ 8441762587411991 then
          if h_8394167236860439 : n ≤ 8394167236860439 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05351 n (by omega) (by omega)
          else
            if h_8417931851976601 : n ≤ 8417931851976601 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05352 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05353 n (by omega) (by omega)
        else
          if h_8465661785720807 : n ≤ 8465661785720807 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05354 n (by omega) (by omega)
          else
            if h_8489629223882579 : n ≤ 8489629223882579 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05355 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05356 n (by omega) (by omega)
      else
        if h_8586176732898833 : n ≤ 8586176732898833 then
          if h_8537764982162903 : n ≤ 8537764982162903 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05357 n (by omega) (by omega)
          else
            if h_8561938009847407 : n ≤ 8561938009847407 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05358 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05359 n (by omega) (by omega)
        else
          if h_8610485894722589 : n ≤ 8610485894722589 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05360 n (by omega) (by omega)
          else
            if h_8634862320847673 : n ≤ 8634862320847673 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05361 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05362 n (by omega) (by omega)
    else
      if h_8807441617411607 : n ≤ 8807441617411607 then
        if h_8733058522028507 : n ≤ 8733058522028507 then
          if h_8683818618992731 : n ≤ 8683818618992731 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05363 n (by omega) (by omega)
          else
            if h_8708404185163477 : n ≤ 8708404185163477 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05364 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05365 n (by omega) (by omega)
        else
          if h_8757783840904073 : n ≤ 8757783840904073 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05366 n (by omega) (by omega)
          else
            if h_8782575969277051 : n ≤ 8782575969277051 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05367 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05368 n (by omega) (by omega)
      else
        if h_8882457183391289 : n ≤ 8882457183391289 then
          if h_8832376431841891 : n ≤ 8832376431841891 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05369 n (by omega) (by omega)
          else
            if h_8857382265357671 : n ≤ 8857382265357671 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05370 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05371 n (by omega) (by omega)
        else
          if h_8932815799538123 : n ≤ 8932815799538123 then
            if h_8907600387462113 : n ≤ 8907600387462113 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05372 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05373 n (by omega) (by omega)
          else
            if h_8958102436399379 : n ≤ 8958102436399379 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05374 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05375 n (by omega) (by omega)
  else
    if h_9293431098801211 : n ≤ 9293431098801211 then
      if h_9137126833205603 : n ≤ 9137126833205603 then
        if h_9059969409953323 : n ≤ 9059969409953323 then
          if h_9008892270906083 : n ≤ 9008892270906083 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05376 n (by omega) (by omega)
          else
            if h_9034390643492881 : n ≤ 9034390643492881 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05377 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05378 n (by omega) (by omega)
        else
          if h_9085619223561053 : n ≤ 9085619223561053 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05379 n (by omega) (by omega)
          else
            if h_9111336786294569 : n ≤ 9111336786294569 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05380 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05381 n (by omega) (by omega)
      else
        if h_9214940862155519 : n ≤ 9214940862155519 then
          if h_9162995059504921 : n ≤ 9162995059504921 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05382 n (by omega) (by omega)
          else
            if h_9188927077806041 : n ≤ 9188927077806041 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05383 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05384 n (by omega) (by omega)
        else
          if h_9241030250214949 : n ≤ 9241030250214949 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05385 n (by omega) (by omega)
          else
            if h_9267194444182049 : n ≤ 9267194444182049 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05386 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05387 n (by omega) (by omega)
    else
      if h_9452398707454421 : n ≤ 9452398707454421 then
        if h_9372576779720981 : n ≤ 9372576779720981 then
          if h_9319737090870197 : n ≤ 9319737090870197 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05388 n (by omega) (by omega)
          else
            if h_9346119895842589 : n ≤ 9346119895842589 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05389 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05390 n (by omega) (by omega)
        else
          if h_9399109450346221 : n ≤ 9399109450346221 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05391 n (by omega) (by omega)
          else
            if h_9425718068459129 : n ≤ 9425718068459129 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05392 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05393 n (by omega) (by omega)
      else
        if h_9532901419070251 : n ≤ 9532901419070251 then
          if h_9479159321098853 : n ≤ 9479159321098853 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05394 n (by omega) (by omega)
          else
            if h_9505994417477351 : n ≤ 9505994417477351 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05395 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05396 n (by omega) (by omega)
        else
          if h_9586955230000571 : n ≤ 9586955230000571 then
            if h_9559889275507003 : n ≤ 9559889275507003 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05397 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05398 n (by omega) (by omega)
          else
            if h_9614096497655623 : n ≤ 9614096497655623 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05399 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05400 n (by omega) (by omega)
