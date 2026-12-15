-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp148
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:15:19.468626+00:00
-- url     : https://prove2.me/submissions/180bca13-6b35-4dbb-97d3-4846856bb4ec

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_f5.hex_62.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07346
import Theorems.hex_9f.hex_f4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07347
import Theorems.hex_52.hex_df.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07348
import Theorems.hex_e5.hex_3b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07349
import Theorems.hex_77.hex_86.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07350
import Theorems.hex_cb.hex_b6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07351
import Theorems.hex_33.hex_09.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07352
import Theorems.hex_79.hex_73.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07353
import Theorems.hex_cb.hex_d7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07354
import Theorems.hex_51.hex_f7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07355
import Theorems.hex_bc.hex_cc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07356
import Theorems.hex_3b.hex_cb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07357
import Theorems.hex_7b.hex_0e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07358
import Theorems.hex_be.hex_67.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07359
import Theorems.hex_6d.hex_9d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07360
import Theorems.hex_81.hex_14.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07361
import Theorems.hex_8e.hex_2b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07362
import Theorems.hex_b6.hex_fe.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07363
import Theorems.hex_40.hex_13.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07364
import Theorems.hex_af.hex_2a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07365
import Theorems.hex_9e.hex_fb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07366
import Theorems.hex_73.hex_e7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07367
import Theorems.hex_cb.hex_b8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07368
import Theorems.hex_7a.hex_c4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07369
import Theorems.hex_04.hex_91.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07370
import Theorems.hex_61.hex_4a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07371
import Theorems.hex_0b.hex_6c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07372
import Theorems.hex_00.hex_36.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07373
import Theorems.hex_b2.hex_9b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07374
import Theorems.hex_e0.hex_4d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07375
import Theorems.hex_c8.hex_a5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07376
import Theorems.hex_36.hex_44.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07377
import Theorems.hex_11.hex_2e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07378
import Theorems.hex_d3.hex_87.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07379
import Theorems.hex_da.hex_38.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07380
import Theorems.hex_18.hex_0c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07381
import Theorems.hex_42.hex_10.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07382
import Theorems.hex_8e.hex_5b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07383
import Theorems.hex_a4.hex_0d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07384
import Theorems.hex_e9.hex_fc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07385
import Theorems.hex_3a.hex_01.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07386
import Theorems.hex_6b.hex_cf.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07387
import Theorems.hex_4d.hex_2c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07388
import Theorems.hex_35.hex_0b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07389
import Theorems.hex_e0.hex_1b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07390
import Theorems.hex_90.hex_27.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07391
import Theorems.hex_63.hex_1b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07392
import Theorems.hex_56.hex_1c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07393
import Theorems.hex_5e.hex_a8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07394

theorem solution (n : Nat)
    (hn : 2356479914408562661 < n) (hupper : n <= 2706634033163334233) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_2521928192805883357 : n ≤ 2521928192805883357 then
    if h_2437800661926544939 : n ≤ 2437800661926544939 then
      if h_2396795438111256253 : n ≤ 2396795438111256253 then
        if h_2376552287270969221 : n ≤ 2376552287270969221 then
          if h_2363151743543593381 : n ≤ 2363151743543593381 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07346 n (by omega) (by omega)
          else
            if h_2369842551980842361 : n ≤ 2369842551980842361 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07347 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07348 n (by omega) (by omega)
        else
          if h_2383280995805184661 : n ≤ 2383280995805184661 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07349 n (by omega) (by omega)
          else
            if h_2390028755165427023 : n ≤ 2390028755165427023 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07350 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07351 n (by omega) (by omega)
      else
        if h_2417211163638604573 : n ≤ 2417211163638604573 then
          if h_2403581485055693009 : n ≤ 2403581485055693009 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07352 n (by omega) (by omega)
          else
            if h_2410386644743487831 : n ≤ 2410386644743487831 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07353 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07354 n (by omega) (by omega)
        else
          if h_2424054914670059303 : n ≤ 2424054914670059303 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07355 n (by omega) (by omega)
          else
            if h_2430918022171794349 : n ≤ 2430918022171794349 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07356 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07357 n (by omega) (by omega)
    else
      if h_2479507716441057641 : n ≤ 2479507716441057641 then
        if h_2458565719836039277 : n ≤ 2458565719836039277 then
          if h_2444702762778354763 : n ≤ 2444702762778354763 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07358 n (by omega) (by omega)
          else
            if h_2451624450571614949 : n ≤ 2451624450571614949 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07359 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07360 n (by omega) (by omega)
        else
          if h_2465526659516979491 : n ≤ 2465526659516979491 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07361 n (by omega) (by omega)
          else
            if h_2472507323628606029 : n ≤ 2472507323628606029 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07362 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07363 n (by omega) (by omega)
      else
        if h_2500627931488897549 : n ≤ 2500627931488897549 then
          if h_2486527936087429873 : n ≤ 2486527936087429873 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07364 n (by omega) (by omega)
          else
            if h_2493567987806616143 : n ≤ 2493567987806616143 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07365 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07366 n (by omega) (by omega)
        else
          if h_2507707955542534061 : n ≤ 2507707955542534061 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07367 n (by omega) (by omega)
          else
            if h_2514808013626958521 : n ≤ 2514808013626958521 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07368 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07369 n (by omega) (by omega)
  else
    if h_2608958383506453551 : n ≤ 2608958383506453551 then
      if h_2565074222233514009 : n ≤ 2565074222233514009 then
        if h_2543409635913829013 : n ≤ 2543409635913829013 then
          if h_2529068402331548683 : n ≤ 2529068402331548683 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07370 n (by omega) (by omega)
          else
            if h_2536228964717253739 : n ≤ 2536228964717253739 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07371 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07372 n (by omega) (by omega)
        else
          if h_2550610772351792219 : n ≤ 2550610772351792219 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07373 n (by omega) (by omega)
          else
            if h_2557832224743977561 : n ≤ 2557832224743977561 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07374 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07375 n (by omega) (by omega)
      else
        if h_2586923090550833473 : n ≤ 2586923090550833473 then
          if h_2572336523088272669 : n ≤ 2572336523088272669 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07376 n (by omega) (by omega)
          else
            if h_2579619523552288169 : n ≤ 2579619523552288169 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07377 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07378 n (by omega) (by omega)
        else
          if h_2594247461239124297 : n ≤ 2594247461239124297 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07379 n (by omega) (by omega)
          else
            if h_2601592566816586289 : n ≤ 2601592566816586289 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07380 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07381 n (by omega) (by omega)
    else
      if h_2653593687774023543 : n ≤ 2653593687774023543 then
        if h_2631181398649815497 : n ≤ 2631181398649815497 then
          if h_2616345120203510837 : n ≤ 2616345120203510837 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07382 n (by omega) (by omega)
          else
            if h_2623752772816200631 : n ≤ 2623752772816200631 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07383 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07384 n (by omega) (by omega)
        else
          if h_2638630999904960443 : n ≤ 2638630999904960443 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07385 n (by omega) (by omega)
          else
            if h_2646101764150189613 : n ≤ 2646101764150189613 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07386 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07387 n (by omega) (by omega)
      else
        if h_2676196725735503963 : n ≤ 2676196725735503963 then
          if h_2661106603175678657 : n ≤ 2661106603175678657 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07388 n (by omega) (by omega)
          else
            if h_2668641005984372149 : n ≤ 2668641005984372149 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07389 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07390 n (by omega) (by omega)
        else
          if h_2691372280984476989 : n ≤ 2691372280984476989 then
            if h_2683773853658221757 : n ≤ 2683773853658221757 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07391 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07392 n (by omega) (by omega)
          else
            if h_2698992364845077101 : n ≤ 2698992364845077101 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07393 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07394 n (by omega) (by omega)
