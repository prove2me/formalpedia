-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp049
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:14:08.639906+00:00
-- url     : https://prove2.me/submissions/ddf8fd8d-ef7e-4d6c-b04e-fd380db32020

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_5f.hex_6e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02401
import Theorems.hex_00.hex_6b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02402
import Theorems.hex_25.hex_45.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02403
import Theorems.hex_61.hex_e1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02404
import Theorems.hex_c5.hex_ac.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02405
import Theorems.hex_6b.hex_e0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02406
import Theorems.hex_dc.hex_49.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02407
import Theorems.hex_d7.hex_51.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02408
import Theorems.hex_b1.hex_13.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02409
import Theorems.hex_f4.hex_ff.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02410
import Theorems.hex_bc.hex_8a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02411
import Theorems.hex_01.hex_84.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02412
import Theorems.hex_b5.hex_6e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02413
import Theorems.hex_9e.hex_c0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02414
import Theorems.hex_65.hex_e7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02415
import Theorems.hex_64.hex_95.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02416
import Theorems.hex_ff.hex_31.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02417
import Theorems.hex_7b.hex_c0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02418
import Theorems.hex_84.hex_14.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02419
import Theorems.hex_7e.hex_2c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02420
import Theorems.hex_d7.hex_b3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02421
import Theorems.hex_63.hex_7e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02422
import Theorems.hex_bc.hex_e8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02423
import Theorems.hex_ae.hex_6c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02424
import Theorems.hex_0e.hex_52.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02425
import Theorems.hex_d6.hex_3d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02426
import Theorems.hex_e0.hex_7c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02427
import Theorems.hex_26.hex_d5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02428
import Theorems.hex_00.hex_de.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02429
import Theorems.hex_92.hex_2b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02430
import Theorems.hex_d3.hex_06.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02431
import Theorems.hex_c3.hex_c3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02432
import Theorems.hex_cd.hex_6c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02433
import Theorems.hex_14.hex_99.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02434
import Theorems.hex_52.hex_99.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02435
import Theorems.hex_b8.hex_52.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02436
import Theorems.hex_0f.hex_9a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02437
import Theorems.hex_96.hex_d0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02438
import Theorems.hex_c7.hex_a4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02439
import Theorems.hex_ff.hex_1b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02440
import Theorems.hex_c6.hex_a3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02441
import Theorems.hex_a1.hex_fe.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02442
import Theorems.hex_3e.hex_e6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02443
import Theorems.hex_30.hex_f8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02444
import Theorems.hex_51.hex_5a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02445
import Theorems.hex_c7.hex_cb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02446
import Theorems.hex_ee.hex_68.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02447
import Theorems.hex_04.hex_70.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02448
import Theorems.hex_4a.hex_e2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02449
import Theorems.hex_e0.hex_ed.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02450

theorem solution (n : Nat)
    (hn : 3443870585447 < n) (hupper : n <= 3896894525047) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_3663386469889 : n ≤ 3663386469889 then
    if h_3547546214351 : n ≤ 3547546214351 then
      if h_3495324027803 : n ≤ 3495324027803 then
        if h_3469501924817 : n ≤ 3469501924817 then
          if h_3452393256451 : n ≤ 3452393256451 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02401 n (by omega) (by omega)
          else
            if h_3460937018873 : n ≤ 3460937018873 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02402 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02403 n (by omega) (by omega)
        else
          if h_3478088026681 : n ≤ 3478088026681 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02404 n (by omega) (by omega)
          else
            if h_3486695376851 : n ≤ 3486695376851 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02405 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02406 n (by omega) (by omega)
      else
        if h_3521338314019 : n ≤ 3521338314019 then
          if h_3503974032287 : n ≤ 3503974032287 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02407 n (by omega) (by omega)
          else
            if h_3512645443399 : n ≤ 3512645443399 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02408 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02409 n (by omega) (by omega)
        else
          if h_3530052697217 : n ≤ 3530052697217 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02410 n (by omega) (by omega)
          else
            if h_3538788646207 : n ≤ 3538788646207 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02411 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02412 n (by omega) (by omega)
    else
      if h_3600548631187 : n ≤ 3600548631187 then
        if h_3573949169599 : n ≤ 3573949169599 then
          if h_3556325455129 : n ≤ 3556325455129 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02413 n (by omega) (by omega)
          else
            if h_3565126422331 : n ≤ 3565126422331 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02414 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02415 n (by omega) (by omega)
        else
          if h_3582793750817 : n ≤ 3582793750817 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02416 n (by omega) (by omega)
          else
            if h_3591660219997 : n ≤ 3591660219997 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02417 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02418 n (by omega) (by omega)
      else
        if h_3627346061947 : n ≤ 3627346061947 then
          if h_3609459039073 : n ≤ 3609459039073 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02419 n (by omega) (by omega)
          else
            if h_3618391497797 : n ≤ 3618391497797 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02420 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02421 n (by omega) (by omega)
        else
          if h_3645321725867 : n ≤ 3645321725867 then
            if h_3636322786373 : n ≤ 3636322786373 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02422 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02423 n (by omega) (by omega)
          else
            if h_3654342935359 : n ≤ 3654342935359 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02424 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02425 n (by omega) (by omega)
  else
    if h_3773670491291 : n ≤ 3773670491291 then
      if h_3718119608089 : n ≤ 3718119608089 then
        if h_3690651577271 : n ≤ 3690651577271 then
          if h_3672452384767 : n ≤ 3672452384767 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02426 n (by omega) (by omega)
          else
            if h_3681540735373 : n ≤ 3681540735373 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02427 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02428 n (by omega) (by omega)
        else
          if h_3699784966177 : n ≤ 3699784966177 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02429 n (by omega) (by omega)
          else
            if h_3708940957811 : n ≤ 3708940957811 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02430 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02431 n (by omega) (by omega)
      else
        if h_3745792072219 : n ≤ 3745792072219 then
          if h_3727320973133 : n ≤ 3727320973133 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02432 n (by omega) (by omega)
          else
            if h_3736545109027 : n ≤ 3736545109027 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02433 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02434 n (by omega) (by omega)
        else
          if h_3755061919153 : n ≤ 3755061919153 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02435 n (by omega) (by omega)
          else
            if h_3764354706641 : n ≤ 3764354706641 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02436 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02437 n (by omega) (by omega)
    else
      if h_3830051337419 : n ≤ 3830051337419 then
        if h_3801756398357 : n ≤ 3801756398357 then
          if h_3783009330097 : n ≤ 3783009330097 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02438 n (by omega) (by omega)
          else
            if h_3792371280017 : n ≤ 3792371280017 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02439 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02440 n (by omega) (by omega)
        else
          if h_3811164742351 : n ≤ 3811164742351 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02441 n (by omega) (by omega)
          else
            if h_3820596369431 : n ≤ 3820596369431 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02442 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02443 n (by omega) (by omega)
      else
        if h_3858556864207 : n ≤ 3858556864207 then
          if h_3839529703907 : n ≤ 3839529703907 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02444 n (by omega) (by omega)
          else
            if h_3849031526797 : n ≤ 3849031526797 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02445 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02446 n (by omega) (by omega)
        else
          if h_3877678315507 : n ≤ 3877678315507 then
            if h_3868105774399 : n ≤ 3868105774399 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02447 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02448 n (by omega) (by omega)
          else
            if h_3887274546241 : n ≤ 3887274546241 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02449 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02450 n (by omega) (by omega)
