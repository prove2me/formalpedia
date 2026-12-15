-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp131
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:15:33.570099+00:00
-- url     : https://prove2.me/submissions/14d1a651-00b4-416b-8b7b-d2bbb51522c0

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_c7.hex_77.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06501
import Theorems.hex_b8.hex_82.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06502
import Theorems.hex_5a.hex_c6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06503
import Theorems.hex_e0.hex_86.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06504
import Theorems.hex_d3.hex_76.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06505
import Theorems.hex_b5.hex_c7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06506
import Theorems.hex_27.hex_78.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06507
import Theorems.hex_4a.hex_d0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06508
import Theorems.hex_e6.hex_74.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06509
import Theorems.hex_57.hex_11.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06510
import Theorems.hex_d1.hex_b7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06511
import Theorems.hex_39.hex_90.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06512
import Theorems.hex_df.hex_de.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06513
import Theorems.hex_71.hex_75.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06514
import Theorems.hex_6a.hex_62.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06515
import Theorems.hex_02.hex_5f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06516
import Theorems.hex_34.hex_d5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06517
import Theorems.hex_36.hex_dd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06518
import Theorems.hex_de.hex_c7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06519
import Theorems.hex_65.hex_b8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06520
import Theorems.hex_4e.hex_9c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06521
import Theorems.hex_38.hex_77.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06522
import Theorems.hex_83.hex_41.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06523
import Theorems.hex_7e.hex_a2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06524
import Theorems.hex_ed.hex_31.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06525
import Theorems.hex_9a.hex_7f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06526
import Theorems.hex_1e.hex_bf.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06527
import Theorems.hex_ee.hex_67.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06528
import Theorems.hex_03.hex_86.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06529
import Theorems.hex_ab.hex_89.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06530
import Theorems.hex_b7.hex_f4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06531
import Theorems.hex_db.hex_2a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06532
import Theorems.hex_cc.hex_1a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06533
import Theorems.hex_6f.hex_96.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06534
import Theorems.hex_85.hex_e3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06535
import Theorems.hex_47.hex_cb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06536
import Theorems.hex_bc.hex_2b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06537
import Theorems.hex_00.hex_e6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06538
import Theorems.hex_4d.hex_58.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06539
import Theorems.hex_d1.hex_73.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06540
import Theorems.hex_3f.hex_d0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06541
import Theorems.hex_3c.hex_78.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06542
import Theorems.hex_98.hex_00.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06543
import Theorems.hex_77.hex_42.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06544
import Theorems.hex_bb.hex_2e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06545
import Theorems.hex_b4.hex_96.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06546
import Theorems.hex_48.hex_be.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06547
import Theorems.hex_eb.hex_26.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06548
import Theorems.hex_d7.hex_af.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06549
import Theorems.hex_d6.hex_6c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06550

theorem solution (n : Nat)
    (hn : 216131755642320989 < n) (hupper : n <= 248949425222306737) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_231961012107470141 : n ≤ 231961012107470141 then
    if h_223590204921809623 : n ≤ 223590204921809623 then
      if h_219829369463796203 : n ≤ 219829369463796203 then
        if h_217972710258471169 : n ≤ 217972710258471169 then
          if h_216743652966812189 : n ≤ 216743652966812189 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06501 n (by omega) (by omega)
          else
            if h_217357319753759261 : n ≤ 217357319753759261 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06502 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06503 n (by omega) (by omega)
        else
          if h_218589850604445323 : n ≤ 218589850604445323 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06504 n (by omega) (by omega)
          else
            if h_219208742650702271 : n ≤ 219208742650702271 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06505 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06506 n (by omega) (by omega)
      else
        if h_221701785469823101 : n ≤ 221701785469823101 then
          if h_220451726223629111 : n ≤ 220451726223629111 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06507 n (by omega) (by omega)
          else
            if h_221075867412841039 : n ≤ 221075867412841039 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06508 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06509 n (by omega) (by omega)
        else
          if h_222329471941780193 : n ≤ 222329471941780193 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06510 n (by omega) (by omega)
          else
            if h_222958943870011549 : n ≤ 222958943870011549 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06511 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06512 n (by omega) (by omega)
    else
      if h_227415438508497797 : n ≤ 227415438508497797 then
        if h_225494708448248761 : n ≤ 225494708448248761 then
          if h_224223254335445077 : n ≤ 224223254335445077 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06513 n (by omega) (by omega)
          else
            if h_224858079652297577 : n ≤ 224858079652297577 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06514 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06515 n (by omega) (by omega)
        else
          if h_226133150176411151 : n ≤ 226133150176411151 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06516 n (by omega) (by omega)
          else
            if h_226773384946509997 : n ≤ 226773384946509997 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06517 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06518 n (by omega) (by omega)
      else
        if h_229352536910246119 : n ≤ 229352536910246119 then
          if h_228059319398096233 : n ≤ 228059319398096233 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06519 n (by omega) (by omega)
          else
            if h_228705012499418563 : n ≤ 228705012499418563 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06520 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06521 n (by omega) (by omega)
        else
          if h_230653071220162133 : n ≤ 230653071220162133 then
            if h_230001902274457871 : n ≤ 230001902274457871 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06522 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06523 n (by omega) (by omega)
          else
            if h_231306119638400141 : n ≤ 231306119638400141 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06524 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06525 n (by omega) (by omega)
  else
    if h_239965737512003821 : n ≤ 239965737512003821 then
      if h_235929473928997001 : n ≤ 235929473928997001 then
        if h_233936807253843857 : n ≤ 233936807253843857 then
          if h_232617761193593641 : n ≤ 232617761193593641 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06526 n (by omega) (by omega)
          else
            if h_233276349581477681 : n ≤ 233276349581477681 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06527 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06528 n (by omega) (by omega)
        else
          if h_234599153813307707 : n ≤ 234599153813307707 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06529 n (by omega) (by omega)
          else
            if h_235263375651831071 : n ≤ 235263375651831071 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06530 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06531 n (by omega) (by omega)
      else
        if h_237939052466322211 : n ≤ 237939052466322211 then
          if h_236597429208606707 : n ≤ 236597429208606707 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06532 n (by omega) (by omega)
          else
            if h_237267287413905383 : n ≤ 237267287413905383 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06533 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06534 n (by omega) (by omega)
        else
          if h_238612689356525761 : n ≤ 238612689356525761 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06535 n (by omega) (by omega)
          else
            if h_239288257834851691 : n ≤ 239288257834851691 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06536 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06537 n (by omega) (by omega)
    else
      if h_244070996002807937 : n ≤ 244070996002807937 then
        if h_242009629217204131 : n ≤ 242009629217204131 then
          if h_240645132427479653 : n ≤ 240645132427479653 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06538 n (by omega) (by omega)
          else
            if h_241326410316653143 : n ≤ 241326410316653143 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06539 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06540 n (by omega) (by omega)
        else
          if h_242694823801063619 : n ≤ 242694823801063619 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06541 n (by omega) (by omega)
          else
            if h_243381939105257177 : n ≤ 243381939105257177 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06542 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06543 n (by omega) (by omega)
      else
        if h_246149885144134567 : n ≤ 246149885144134567 then
          if h_244761989678110397 : n ≤ 244761989678110397 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06544 n (by omega) (by omega)
          else
            if h_245454950983694159 : n ≤ 245454950983694159 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06545 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06546 n (by omega) (by omega)
        else
          if h_247545689747448011 : n ≤ 247545689747448011 then
            if h_246846795335925793 : n ≤ 246846795335925793 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06547 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06548 n (by omega) (by omega)
          else
            if h_248246565621778667 : n ≤ 248246565621778667 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06549 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06550 n (by omega) (by omega)
