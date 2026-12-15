-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp130
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:15:33.634607+00:00
-- url     : https://prove2.me/submissions/c87930d6-69b5-4257-92cb-a87763d28e33

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_a6.hex_aa.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06451
import Theorems.hex_a7.hex_05.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06452
import Theorems.hex_73.hex_bd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06453
import Theorems.hex_7a.hex_9c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06454
import Theorems.hex_b7.hex_1c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06455
import Theorems.hex_20.hex_44.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06456
import Theorems.hex_40.hex_4d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06457
import Theorems.hex_82.hex_55.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06458
import Theorems.hex_57.hex_8c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06459
import Theorems.hex_57.hex_12.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06460
import Theorems.hex_e1.hex_e7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06461
import Theorems.hex_5f.hex_1b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06462
import Theorems.hex_64.hex_0c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06463
import Theorems.hex_ca.hex_e7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06464
import Theorems.hex_72.hex_42.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06465
import Theorems.hex_6a.hex_5f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06466
import Theorems.hex_3d.hex_1a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06467
import Theorems.hex_21.hex_98.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06468
import Theorems.hex_77.hex_cf.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06469
import Theorems.hex_c4.hex_12.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06470
import Theorems.hex_f4.hex_5a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06471
import Theorems.hex_c5.hex_0a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06472
import Theorems.hex_87.hex_95.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06473
import Theorems.hex_5b.hex_51.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06474
import Theorems.hex_74.hex_46.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06475
import Theorems.hex_8b.hex_72.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06476
import Theorems.hex_dd.hex_a1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06477
import Theorems.hex_c3.hex_a9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06478
import Theorems.hex_d4.hex_b0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06479
import Theorems.hex_9d.hex_84.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06480
import Theorems.hex_e0.hex_2a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06481
import Theorems.hex_06.hex_be.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06482
import Theorems.hex_d4.hex_de.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06483
import Theorems.hex_81.hex_58.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06484
import Theorems.hex_5e.hex_01.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06485
import Theorems.hex_a7.hex_47.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06486
import Theorems.hex_66.hex_b3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06487
import Theorems.hex_f9.hex_ea.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06488
import Theorems.hex_2c.hex_ab.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06489
import Theorems.hex_0c.hex_97.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06490
import Theorems.hex_a0.hex_3c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06491
import Theorems.hex_b7.hex_83.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06492
import Theorems.hex_5f.hex_8a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06493
import Theorems.hex_de.hex_0a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06494
import Theorems.hex_15.hex_43.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06495
import Theorems.hex_23.hex_0a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06496
import Theorems.hex_dc.hex_9d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06497
import Theorems.hex_7d.hex_a1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06498
import Theorems.hex_08.hex_df.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06499
import Theorems.hex_07.hex_4e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06500

theorem solution (n : Nat)
    (hn : 187640393798056393 < n) (hupper : n <= 216131755642320989) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_201382975595920361 : n ≤ 201382975595920361 then
    if h_194115601724530481 : n ≤ 194115601724530481 then
      if h_190850536254429193 : n ≤ 190850536254429193 then
        if h_189238655020063321 : n ≤ 189238655020063321 then
          if h_188171654414400067 : n ≤ 188171654414400067 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06451 n (by omega) (by omega)
          else
            if h_188704420151992009 : n ≤ 188704420151992009 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06452 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06453 n (by omega) (by omega)
        else
          if h_189774437066617801 : n ≤ 189774437066617801 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06454 n (by omega) (by omega)
          else
            if h_190311718105095607 : n ≤ 190311718105095607 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06455 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06456 n (by omega) (by omega)
      else
        if h_192476132259141097 : n ≤ 192476132259141097 then
          if h_191390884283382461 : n ≤ 191390884283382461 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06457 n (by omega) (by omega)
          else
            if h_191932712923512101 : n ≤ 191932712923512101 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06458 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06459 n (by omega) (by omega)
        else
          if h_193021087722439927 : n ≤ 193021087722439927 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06460 n (by omega) (by omega)
          else
            if h_193567560614077399 : n ≤ 193567560614077399 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06461 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06462 n (by omega) (by omega)
    else
      if h_197436599502432331 : n ≤ 197436599502432331 then
        if h_195769062503354953 : n ≤ 195769062503354953 then
          if h_194665198489602727 : n ≤ 194665198489602727 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06463 n (by omega) (by omega)
          else
            if h_195216354223229231 : n ≤ 195216354223229231 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06464 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06465 n (by omega) (by omega)
        else
          if h_196323343473570361 : n ≤ 196323343473570361 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06466 n (by omega) (by omega)
          else
            if h_196879180021510219 : n ≤ 196879180021510219 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06467 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06468 n (by omega) (by omega)
      else
        if h_199118338069226969 : n ≤ 199118338069226969 then
          if h_197995602543580711 : n ≤ 197995602543580711 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06469 n (by omega) (by omega)
          else
            if h_198556187201469289 : n ≤ 198556187201469289 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06470 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06471 n (by omega) (by omega)
        else
          if h_200247459052523291 : n ≤ 200247459052523291 then
            if h_199682101375108153 : n ≤ 199682101375108153 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06472 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06473 n (by omega) (by omega)
          else
            if h_200814413602066853 : n ≤ 200814413602066853 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06474 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06475 n (by omega) (by omega)
  else
    if h_208332233142178283 : n ≤ 208332233142178283 then
      if h_204828043586010349 : n ≤ 204828043586010349 then
        if h_203098197891841831 : n ≤ 203098197891841831 then
          if h_201953123255057479 : n ≤ 201953123255057479 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06476 n (by omega) (by omega)
          else
            if h_202524836488930451 : n ≤ 202524836488930451 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06477 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06478 n (by omega) (by omega)
        else
          if h_203673184809847057 : n ≤ 203673184809847057 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06479 n (by omega) (by omega)
          else
            if h_204249751824926333 : n ≤ 204249751824926333 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06480 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06481 n (by omega) (by omega)
      else
        if h_206572717682477207 : n ≤ 206572717682477207 then
          if h_205407973094627101 : n ≤ 205407973094627101 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06482 n (by omega) (by omega)
          else
            if h_205989530275114643 : n ≤ 205989530275114643 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06483 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06484 n (by omega) (by omega)
        else
          if h_207157579691268641 : n ≤ 207157579691268641 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06485 n (by omega) (by omega)
          else
            if h_207744089782895249 : n ≤ 207744089782895249 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06486 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06487 n (by omega) (by omega)
    else
      if h_211896398904699527 : n ≤ 211896398904699527 then
        if h_210106780920656689 : n ≤ 210106780920656689 then
          if h_208922080155150463 : n ≤ 208922080155150463 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06488 n (by omega) (by omega)
          else
            if h_209513587553434189 : n ≤ 209513587553434189 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06489 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06490 n (by omega) (by omega)
        else
          if h_210701640972729917 : n ≤ 210701640972729917 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06491 n (by omega) (by omega)
          else
            if h_211298165612973431 : n ≤ 211298165612973431 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06492 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06493 n (by omega) (by omega)
      else
        if h_213701270800357141 : n ≤ 213701270800357141 then
          if h_212496339915390029 : n ≤ 212496339915390029 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06494 n (by omega) (by omega)
          else
            if h_213097938677822519 : n ≤ 213097938677822519 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06495 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06496 n (by omega) (by omega)
        else
          if h_214913081432330063 : n ≤ 214913081432330063 then
            if h_214306316851910561 : n ≤ 214306316851910561 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06497 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06498 n (by omega) (by omega)
          else
            if h_215521557005137333 : n ≤ 215521557005137333 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06499 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06500 n (by omega) (by omega)
