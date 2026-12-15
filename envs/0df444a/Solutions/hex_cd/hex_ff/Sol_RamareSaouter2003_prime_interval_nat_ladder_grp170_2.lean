-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp170
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:14:59.782623+00:00
-- url     : https://prove2.me/submissions/ec2013fe-e7d0-421a-a1b3-231d198c7a17

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_0b.hex_11.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08424
import Theorems.hex_8f.hex_5a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08425
import Theorems.hex_eb.hex_51.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08426
import Theorems.hex_e3.hex_03.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08427
import Theorems.hex_f5.hex_65.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08428
import Theorems.hex_4d.hex_5a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08429
import Theorems.hex_a5.hex_08.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08430
import Theorems.hex_e6.hex_dc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08431
import Theorems.hex_42.hex_3c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08432
import Theorems.hex_b0.hex_62.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08433
import Theorems.hex_70.hex_7d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08434
import Theorems.hex_e5.hex_f0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08435
import Theorems.hex_aa.hex_86.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08436
import Theorems.hex_7e.hex_b5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08437
import Theorems.hex_0f.hex_7d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08438
import Theorems.hex_8f.hex_b8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08439
import Theorems.hex_03.hex_d5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08440
import Theorems.hex_a2.hex_95.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08441
import Theorems.hex_d3.hex_9b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08442
import Theorems.hex_b1.hex_47.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08443
import Theorems.hex_b4.hex_67.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08444
import Theorems.hex_f2.hex_02.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08445
import Theorems.hex_e5.hex_a8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08446
import Theorems.hex_46.hex_c6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08447
import Theorems.hex_95.hex_98.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08448
import Theorems.hex_ef.hex_e4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08449
import Theorems.hex_2e.hex_7b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08450
import Theorems.hex_e7.hex_a5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08451
import Theorems.hex_f7.hex_59.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08452
import Theorems.hex_f4.hex_28.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08453
import Theorems.hex_73.hex_01.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08454
import Theorems.hex_1a.hex_3c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08455
import Theorems.hex_74.hex_3d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08456
import Theorems.hex_de.hex_e5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08457
import Theorems.hex_f5.hex_82.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08458
import Theorems.hex_d1.hex_b0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08459
import Theorems.hex_54.hex_62.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08460
import Theorems.hex_f3.hex_3b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08461
import Theorems.hex_71.hex_d5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08462
import Theorems.hex_1b.hex_ba.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08463
import Theorems.hex_21.hex_18.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08464
import Theorems.hex_7f.hex_c2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08465
import Theorems.hex_5e.hex_af.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08466
import Theorems.hex_bb.hex_bf.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08467
import Theorems.hex_da.hex_cd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08468
import Theorems.hex_b6.hex_82.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08469
import Theorems.hex_6a.hex_64.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08470
import Theorems.hex_fc.hex_9e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08471
import Theorems.hex_4c.hex_fb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08472

theorem solution (n : Nat)
    (hn : 43382410637006540717 < n) (hupper : n <= 48896242901857136909) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_46000691668654000969 : n ≤ 46000691668654000969 then
    if h_44672373621690855701 : n ≤ 44672373621690855701 then
      if h_44022667435523166127 : n ≤ 44022667435523166127 then
        if h_43701366626237790037 : n ≤ 43701366626237790037 then
          if h_43488469588277521253 : n ≤ 43488469588277521253 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08424 n (by omega) (by omega)
          else
            if h_43594788111167080877 : n ≤ 43594788111167080877 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08425 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08426 n (by omega) (by omega)
        else
          if h_43808205612658382537 : n ≤ 43808205612658382537 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08427 n (by omega) (by omega)
          else
            if h_43915305452150207267 : n ≤ 43915305452150207267 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08428 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08429 n (by omega) (by omega)
      else
        if h_44346330828614230453 : n ≤ 44346330828614230453 then
          if h_44130291959931299711 : n ≤ 44130291959931299711 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08430 n (by omega) (by omega)
          else
            if h_44238179440005300943 : n ≤ 44238179440005300943 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08431 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08432 n (by omega) (by omega)
        else
          if h_44454746643298088921 : n ≤ 44454746643298088921 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08433 n (by omega) (by omega)
          else
            if h_44563427333428606997 : n ≤ 44563427333428606997 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08434 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08435 n (by omega) (by omega)
    else
      if h_45331667003494429163 : n ≤ 45331667003494429163 then
        if h_45000812880845170967 : n ≤ 45000812880845170967 then
          if h_44781586557519474059 : n ≤ 44781586557519474059 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08436 n (by omega) (by omega)
          else
            if h_44891065705357660417 : n ≤ 44891065705357660417 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08437 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08438 n (by omega) (by omega)
        else
          if h_45110828104023883609 : n ≤ 45110828104023883609 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08439 n (by omega) (by omega)
          else
            if h_45221112902944692139 : n ≤ 45221112902944692139 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08440 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08441 n (by omega) (by omega)
      else
        if h_45664954243279923841 : n ≤ 45664954243279923841 then
          if h_45442491655502573683 : n ≤ 45442491655502573683 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08442 n (by omega) (by omega)
          else
            if h_45553587312904074931 : n ≤ 45553587312904074931 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08443 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08444 n (by omega) (by omega)
        else
          if h_45776593524530198221 : n ≤ 45776593524530198221 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08445 n (by omega) (by omega)
          else
            if h_45888505589961178399 : n ≤ 45888505589961178399 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08446 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08447 n (by omega) (by omega)
  else
    if h_47368507880699997883 : n ≤ 47368507880699997883 then
      if h_46679589794267141759 : n ≤ 46679589794267141759 then
        if h_46338897547230286489 : n ≤ 46338897547230286489 then
          if h_46113151969243264603 : n ≤ 46113151969243264603 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08448 n (by omega) (by omega)
          else
            if h_46225887220774254899 : n ≤ 46225887220774254899 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08449 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08450 n (by omega) (by omega)
        else
          if h_46452184447862940583 : n ≤ 46452184447862940583 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08451 n (by omega) (by omega)
          else
            if h_46565748033783727927 : n ≤ 46565748033783727927 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08452 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08453 n (by omega) (by omega)
      else
        if h_47022787389260395963 : n ≤ 47022787389260395963 then
          if h_46793709817941794203 : n ≤ 46793709817941794203 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08454 n (by omega) (by omega)
          else
            if h_46908108694666251829 : n ≤ 46908108694666251829 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08455 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08456 n (by omega) (by omega)
        else
          if h_47137746372145933799 : n ≤ 47137746372145933799 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08457 n (by omega) (by omega)
          else
            if h_47252986433510739743 : n ≤ 47252986433510739743 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08458 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08459 n (by omega) (by omega)
    else
      if h_48067592748582932117 : n ≤ 48067592748582932117 then
        if h_47716769878561899097 : n ≤ 47716769878561899097 then
          if h_47484311904152195273 : n ≤ 47484311904152195273 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08460 n (by omega) (by omega)
          else
            if h_47600398649800886581 : n ≤ 47600398649800886581 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08461 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08462 n (by omega) (by omega)
        else
          if h_47833425475489643849 : n ≤ 47833425475489643849 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08463 n (by omega) (by omega)
          else
            if h_47950366392843338657 : n ≤ 47950366392843338657 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08464 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08465 n (by omega) (by omega)
      else
        if h_48420994821335851241 : n ≤ 48420994821335851241 then
          if h_48185106040783038209 : n ≤ 48185106040783038209 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08466 n (by omega) (by omega)
          else
            if h_48302906583351579431 : n ≤ 48302906583351579431 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08467 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08468 n (by omega) (by omega)
        else
          if h_48658038569315995361 : n ≤ 48658038569315995361 then
            if h_48539372076389484539 : n ≤ 48539372076389484539 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08469 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08470 n (by omega) (by omega)
          else
            if h_48776995375816742291 : n ≤ 48776995375816742291 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08471 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08472 n (by omega) (by omega)
