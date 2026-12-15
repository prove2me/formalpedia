-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp091
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:12:54.816267+00:00
-- url     : https://prove2.me/submissions/22de7a85-cc15-4940-8adc-6bf158e90190

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_68.hex_4a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04501
import Theorems.hex_77.hex_b5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04502
import Theorems.hex_57.hex_01.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04503
import Theorems.hex_82.hex_be.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04504
import Theorems.hex_63.hex_74.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04505
import Theorems.hex_00.hex_23.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04506
import Theorems.hex_fd.hex_f4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04507
import Theorems.hex_b6.hex_cc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04508
import Theorems.hex_d0.hex_8b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04509
import Theorems.hex_de.hex_19.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04510
import Theorems.hex_84.hex_f8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04511
import Theorems.hex_ee.hex_88.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04512
import Theorems.hex_a2.hex_2b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04513
import Theorems.hex_1a.hex_f1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04514
import Theorems.hex_9e.hex_99.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04515
import Theorems.hex_61.hex_71.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04516
import Theorems.hex_b7.hex_59.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04517
import Theorems.hex_dc.hex_f6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04518
import Theorems.hex_99.hex_7c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04519
import Theorems.hex_57.hex_c3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04520
import Theorems.hex_d6.hex_26.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04521
import Theorems.hex_64.hex_d8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04522
import Theorems.hex_4a.hex_27.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04523
import Theorems.hex_6e.hex_c7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04524
import Theorems.hex_74.hex_44.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04525
import Theorems.hex_4f.hex_c6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04526
import Theorems.hex_d6.hex_b6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04527
import Theorems.hex_42.hex_ba.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04528
import Theorems.hex_20.hex_73.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04529
import Theorems.hex_ec.hex_6b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04530
import Theorems.hex_cc.hex_3e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04531
import Theorems.hex_3a.hex_62.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04532
import Theorems.hex_ec.hex_70.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04533
import Theorems.hex_66.hex_83.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04534
import Theorems.hex_fe.hex_c5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04535
import Theorems.hex_fc.hex_9d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04536
import Theorems.hex_2f.hex_1b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04537
import Theorems.hex_0f.hex_77.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04538
import Theorems.hex_a5.hex_af.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04539
import Theorems.hex_88.hex_71.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04540
import Theorems.hex_37.hex_b7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04541
import Theorems.hex_cd.hex_be.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04542
import Theorems.hex_c6.hex_a3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04543
import Theorems.hex_4f.hex_d8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04544
import Theorems.hex_41.hex_61.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04545
import Theorems.hex_cf.hex_14.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04546
import Theorems.hex_49.hex_32.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04547
import Theorems.hex_57.hex_1a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04548
import Theorems.hex_c6.hex_4b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04549
import Theorems.hex_57.hex_16.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04550

theorem solution (n : Nat)
    (hn : 757347815694311 < n) (hupper : n <= 872308179808937) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_812793980369599 : n ≤ 812793980369599 then
    if h_783472959459209 : n ≤ 783472959459209 then
      if h_770300281436557 : n ≤ 770300281436557 then
        if h_763796530021817 : n ≤ 763796530021817 then
          if h_759490932421411 : n ≤ 759490932421411 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04501 n (by omega) (by omega)
          else
            if h_761640278138449 : n ≤ 761640278138449 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04502 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04503 n (by omega) (by omega)
        else
          if h_765958542326179 : n ≤ 765958542326179 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04504 n (by omega) (by omega)
          else
            if h_768126490805873 : n ≤ 768126490805873 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04505 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04506 n (by omega) (by omega)
      else
        if h_776856800233799 : n ≤ 776856800233799 then
          if h_772478753557339 : n ≤ 772478753557339 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04507 n (by omega) (by omega)
          else
            if h_774664756527191 : n ≤ 774664756527191 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04508 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04509 n (by omega) (by omega)
        else
          if h_779056298442283 : n ≤ 779056298442283 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04510 n (by omega) (by omega)
          else
            if h_781262033885483 : n ≤ 781262033885483 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04511 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04512 n (by omega) (by omega)
    else
      if h_796872261355691 : n ≤ 796872261355691 then
        if h_790143088152377 : n ≤ 790143088152377 then
          if h_785690709044203 : n ≤ 785690709044203 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04513 n (by omega) (by omega)
          else
            if h_787914119975993 : n ≤ 787914119975993 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04514 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04515 n (by omega) (by omega)
        else
          if h_792379316426723 : n ≤ 792379316426723 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04516 n (by omega) (by omega)
          else
            if h_794622481910837 : n ≤ 794622481910837 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04517 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04518 n (by omega) (by omega)
      else
        if h_803658314265293 : n ≤ 803658314265293 then
          if h_799127991241289 : n ≤ 799127991241289 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04519 n (by omega) (by omega)
          else
            if h_801389683191151 : n ≤ 801389683191151 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04520 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04521 n (by omega) (by omega)
        else
          if h_808211500740289 : n ≤ 808211500740289 then
            if h_805932705173447 : n ≤ 805932705173447 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04522 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04523 n (by omega) (by omega)
          else
            if h_810499330341497 : n ≤ 810499330341497 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04524 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04525 n (by omega) (by omega)
  else
    if h_840837020640943 : n ≤ 840837020640943 then
      if h_826694864910331 : n ≤ 826694864910331 then
        if h_819713770361107 : n ≤ 819713770361107 then
          if h_815095187389789 : n ≤ 815095187389789 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04526 n (by omega) (by omega)
          else
            if h_817400216370889 : n ≤ 817400216370889 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04527 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04528 n (by omega) (by omega)
        else
          if h_822034090771961 : n ≤ 822034090771961 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04529 n (by omega) (by omega)
          else
            if h_824361079588307 : n ≤ 824361079588307 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04530 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04531 n (by omega) (by omega)
      else
        if h_833736166209073 : n ≤ 833736166209073 then
          if h_829035172376039 : n ≤ 829035172376039 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04532 n (by omega) (by omega)
          else
            if h_831382364534809 : n ≤ 831382364534809 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04533 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04534 n (by omega) (by omega)
        else
          if h_836096706893449 : n ≤ 836096706893449 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04535 n (by omega) (by omega)
          else
            if h_838463422211377 : n ≤ 838463422211377 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04536 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04537 n (by omega) (by omega)
    else
      if h_855218662120429 : n ≤ 855218662120429 then
        if h_847996113333163 : n ≤ 847996113333163 then
          if h_843217399743269 : n ≤ 843217399743269 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04538 n (by omega) (by omega)
          else
            if h_845603760629249 : n ≤ 845603760629249 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04539 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04540 n (by omega) (by omega)
        else
          if h_850396746974903 : n ≤ 850396746974903 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04541 n (by omega) (by omega)
          else
            if h_852804451789999 : n ≤ 852804451789999 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04542 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04543 n (by omega) (by omega)
      else
        if h_862499969930171 : n ≤ 862499969930171 then
          if h_857639328927833 : n ≤ 857639328927833 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04544 n (by omega) (by omega)
          else
            if h_860066055973093 : n ≤ 860066055973093 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04545 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04546 n (by omega) (by omega)
        else
          if h_867389956697963 : n ≤ 867389956697963 then
            if h_864941854296827 : n ≤ 864941854296827 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04547 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04548 n (by omega) (by omega)
          else
            if h_869845649173049 : n ≤ 869845649173049 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04549 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04550 n (by omega) (by omega)
