-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp111
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:15:55.52033+00:00
-- url     : https://prove2.me/submissions/4025c536-1556-4088-95f4-22cd64613d65

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_22.hex_8f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05501
import Theorems.hex_a2.hex_6f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05502
import Theorems.hex_1b.hex_f6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05503
import Theorems.hex_85.hex_f0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05504
import Theorems.hex_3d.hex_b8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05505
import Theorems.hex_39.hex_49.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05506
import Theorems.hex_a3.hex_43.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05507
import Theorems.hex_44.hex_da.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05508
import Theorems.hex_25.hex_69.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05509
import Theorems.hex_d8.hex_fd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05510
import Theorems.hex_18.hex_db.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05511
import Theorems.hex_cc.hex_f8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05512
import Theorems.hex_94.hex_b4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05513
import Theorems.hex_12.hex_cd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05514
import Theorems.hex_38.hex_18.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05515
import Theorems.hex_6e.hex_3b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05516
import Theorems.hex_b4.hex_58.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05517
import Theorems.hex_80.hex_bb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05518
import Theorems.hex_bc.hex_44.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05519
import Theorems.hex_c2.hex_92.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05520
import Theorems.hex_42.hex_dc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05521
import Theorems.hex_2c.hex_06.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05522
import Theorems.hex_36.hex_eb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05523
import Theorems.hex_fb.hex_29.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05524
import Theorems.hex_1f.hex_9f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05525
import Theorems.hex_09.hex_87.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05526
import Theorems.hex_f8.hex_3f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05527
import Theorems.hex_79.hex_a6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05528
import Theorems.hex_ce.hex_97.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05529
import Theorems.hex_4e.hex_61.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05530
import Theorems.hex_37.hex_61.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05531
import Theorems.hex_63.hex_0b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05532
import Theorems.hex_dc.hex_4b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05533
import Theorems.hex_16.hex_23.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05534
import Theorems.hex_a9.hex_13.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05535
import Theorems.hex_72.hex_f7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05536
import Theorems.hex_75.hex_51.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05537
import Theorems.hex_96.hex_b6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05538
import Theorems.hex_da.hex_59.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05539
import Theorems.hex_70.hex_93.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05540
import Theorems.hex_5e.hex_3c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05541
import Theorems.hex_d1.hex_9b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05542
import Theorems.hex_94.hex_1f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05543
import Theorems.hex_a3.hex_0f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05544
import Theorems.hex_57.hex_15.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05545
import Theorems.hex_21.hex_88.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05546
import Theorems.hex_e4.hex_18.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05547
import Theorems.hex_38.hex_91.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05548
import Theorems.hex_f6.hex_ee.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05549
import Theorems.hex_21.hex_29.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05550

theorem solution (n : Nat)
    (hn : 12791132576439523 < n) (hupper : n <= 14733209110173557) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_13727866358159687 : n ≤ 13727866358159687 then
    if h_13232493570143149 : n ≤ 13232493570143149 then
      if h_13009932081098531 : n ≤ 13009932081098531 then
        if h_12900064140292073 : n ≤ 12900064140292073 then
          if h_12827341568790487 : n ≤ 12827341568790487 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05501 n (by omega) (by omega)
          else
            if h_12863653685173097 : n ≤ 12863653685173097 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05502 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05503 n (by omega) (by omega)
        else
          if h_12936585430130611 : n ≤ 12936585430130611 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05504 n (by omega) (by omega)
          else
            if h_12973201391712797 : n ≤ 12973201391712797 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05505 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05506 n (by omega) (by omega)
      else
        if h_13120743086825021 : n ≤ 13120743086825021 then
          if h_13046764937757851 : n ≤ 13046764937757851 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05507 n (by omega) (by omega)
          else
            if h_13083704308227461 : n ≤ 13083704308227461 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05508 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05509 n (by omega) (by omega)
        else
          if h_13157884918295077 : n ≤ 13157884918295077 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05510 n (by omega) (by omega)
          else
            if h_13195135770278507 : n ≤ 13195135770278507 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05511 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05512 n (by omega) (by omega)
    else
      if h_13458865815480167 : n ≤ 13458865815480167 then
        if h_13345197104325551 : n ≤ 13345197104325551 then
          if h_13269958318847609 : n ≤ 13269958318847609 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05513 n (by omega) (by omega)
          else
            if h_13307526785431523 : n ≤ 13307526785431523 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05514 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05515 n (by omega) (by omega)
        else
          if h_13382980132719749 : n ≤ 13382980132719749 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05516 n (by omega) (by omega)
          else
            if h_13420868237511859 : n ≤ 13420868237511859 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05517 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05518 n (by omega) (by omega)
      else
        if h_13573506119811839 : n ≤ 13573506119811839 then
          if h_13496971713425257 : n ≤ 13496971713425257 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05519 n (by omega) (by omega)
          else
            if h_13535184756202957 : n ≤ 13535184756202957 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05520 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05521 n (by omega) (by omega)
        else
          if h_13650474681278329 : n ≤ 13650474681278329 then
            if h_13611936465570593 : n ≤ 13611936465570593 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05522 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05523 n (by omega) (by omega)
          else
            if h_13689123057791089 : n ≤ 13689123057791089 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05524 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05525 n (by omega) (by omega)
  else
    if h_14201574607919269 : n ≤ 14201574607919269 then
      if h_13962713110135121 : n ≤ 13962713110135121 then
        if h_13844785783946077 : n ≤ 13844785783946077 then
          if h_13766730127690759 : n ≤ 13766730127690759 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05526 n (by omega) (by omega)
          else
            if h_13805703352396693 : n ≤ 13805703352396693 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05527 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05528 n (by omega) (by omega)
        else
          if h_13883984024041303 : n ≤ 13883984024041303 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05529 n (by omega) (by omega)
          else
            if h_13923293132301961 : n ≤ 13923293132301961 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05530 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05531 n (by omega) (by omega)
      else
        if h_14081644157374193 : n ≤ 14081644157374193 then
          if h_14002243716681421 : n ≤ 14002243716681421 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05532 n (by omega) (by omega)
          else
            if h_14041888268295577 : n ≤ 14041888268295577 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05533 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05534 n (by omega) (by omega)
        else
          if h_14121509488146427 : n ≤ 14121509488146427 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05535 n (by omega) (by omega)
          else
            if h_14161482814605013 : n ≤ 14161482814605013 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05536 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05537 n (by omega) (by omega)
    else
      if h_14444510055564529 : n ≤ 14444510055564529 then
        if h_14322516481996687 : n ≤ 14322516481996687 then
          if h_14241768650105083 : n ≤ 14241768650105083 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05538 n (by omega) (by omega)
          else
            if h_14282085465734531 : n ≤ 14282085465734531 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05539 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05540 n (by omega) (by omega)
        else
          if h_14363066236361959 : n ≤ 14363066236361959 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05541 n (by omega) (by omega)
          else
            if h_14403729722362459 : n ≤ 14403729722362459 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05542 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05543 n (by omega) (by omega)
      else
        if h_14567538277156027 : n ≤ 14567538277156027 then
          if h_14485400979323947 : n ≤ 14485400979323947 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05544 n (by omega) (by omega)
          else
            if h_14526410237019641 : n ≤ 14526410237019641 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05545 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05546 n (by omega) (by omega)
        else
          if h_14650136284158937 : n ≤ 14650136284158937 then
            if h_14608779324167543 : n ≤ 14608779324167543 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05547 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05548 n (by omega) (by omega)
          else
            if h_14691613525422187 : n ≤ 14691613525422187 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05549 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05550 n (by omega) (by omega)
