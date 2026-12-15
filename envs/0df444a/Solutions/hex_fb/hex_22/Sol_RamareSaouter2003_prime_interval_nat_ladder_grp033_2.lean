-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp033
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:14:25.258129+00:00
-- url     : https://prove2.me/submissions/59ec4e79-b3e3-42c1-a0a5-0ccb1ce829ba

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_3e.hex_70.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01601
import Theorems.hex_0d.hex_86.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01602
import Theorems.hex_27.hex_6a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01603
import Theorems.hex_f9.hex_64.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01604
import Theorems.hex_dd.hex_ba.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01605
import Theorems.hex_04.hex_03.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01606
import Theorems.hex_22.hex_8a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01607
import Theorems.hex_92.hex_77.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01608
import Theorems.hex_4d.hex_66.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01609
import Theorems.hex_c2.hex_c8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01610
import Theorems.hex_37.hex_c0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01611
import Theorems.hex_ec.hex_8e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01612
import Theorems.hex_bf.hex_12.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01613
import Theorems.hex_2d.hex_98.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01614
import Theorems.hex_d6.hex_7f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01615
import Theorems.hex_3b.hex_ad.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01616
import Theorems.hex_38.hex_91.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01617
import Theorems.hex_66.hex_23.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01618
import Theorems.hex_61.hex_1c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01619
import Theorems.hex_fd.hex_ea.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01620
import Theorems.hex_cc.hex_59.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01621
import Theorems.hex_39.hex_17.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01622
import Theorems.hex_e7.hex_8c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01623
import Theorems.hex_9c.hex_8a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01624
import Theorems.hex_6f.hex_d7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01625
import Theorems.hex_bc.hex_29.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01626
import Theorems.hex_a5.hex_c2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01627
import Theorems.hex_12.hex_96.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01628
import Theorems.hex_52.hex_b4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01629
import Theorems.hex_06.hex_3c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01630
import Theorems.hex_bb.hex_a0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01631
import Theorems.hex_fd.hex_51.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01632
import Theorems.hex_ef.hex_db.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01633
import Theorems.hex_65.hex_38.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01634
import Theorems.hex_22.hex_f4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01635
import Theorems.hex_38.hex_15.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01636
import Theorems.hex_71.hex_eb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01637
import Theorems.hex_b3.hex_c8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01638
import Theorems.hex_27.hex_ab.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01639
import Theorems.hex_b5.hex_a4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01640
import Theorems.hex_f6.hex_37.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01641
import Theorems.hex_fb.hex_78.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01642
import Theorems.hex_23.hex_28.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01643
import Theorems.hex_03.hex_1a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01644
import Theorems.hex_2a.hex_d8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01645
import Theorems.hex_44.hex_a8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01646
import Theorems.hex_2f.hex_b1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01647
import Theorems.hex_3b.hex_6e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01648
import Theorems.hex_a2.hex_db.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01649
import Theorems.hex_d6.hex_2d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01650

theorem solution (n : Nat)
    (hn : 455423937959 < n) (hupper : n <= 516674572321) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_485074565777 : n ≤ 485074565777 then
    if h_469420809181 : n ≤ 469420809181 then
      if h_462368923909 : n ≤ 462368923909 then
        if h_458883171287 : n ≤ 458883171287 then
          if h_456574081753 : n ≤ 456574081753 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01601 n (by omega) (by omega)
          else
            if h_457727157077 : n ≤ 457727157077 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01602 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01603 n (by omega) (by omega)
        else
          if h_460042132133 : n ≤ 460042132133 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01604 n (by omega) (by omega)
          else
            if h_461204047151 : n ≤ 461204047151 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01605 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01606 n (by omega) (by omega)
      else
        if h_465881400979 : n ≤ 465881400979 then
          if h_463536770083 : n ≤ 463536770083 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01607 n (by omega) (by omega)
          else
            if h_464707593169 : n ≤ 464707593169 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01608 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01609 n (by omega) (by omega)
        else
          if h_467058201041 : n ≤ 467058201041 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01610 n (by omega) (by omega)
          else
            if h_468238001237 : n ≤ 468238001237 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01611 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01612 n (by omega) (by omega)
    else
      if h_476581254251 : n ≤ 476581254251 then
        if h_472987356979 : n ≤ 472987356979 then
          if h_470606632579 : n ≤ 470606632579 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01613 n (by omega) (by omega)
          else
            if h_471795479263 : n ≤ 471795479263 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01614 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01615 n (by omega) (by omega)
        else
          if h_474182273429 : n ≤ 474182273429 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01616 n (by omega) (by omega)
          else
            if h_475380236621 : n ≤ 475380236621 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01617 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01618 n (by omega) (by omega)
      else
        if h_480202712659 : n ≤ 480202712659 then
          if h_477785334239 : n ≤ 477785334239 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01619 n (by omega) (by omega)
          else
            if h_478992484423 : n ≤ 478992484423 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01620 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01621 n (by omega) (by omega)
        else
          if h_482632435393 : n ≤ 482632435393 then
            if h_481416027031 : n ≤ 481416027031 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01622 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01623 n (by omega) (by omega)
          else
            if h_483851945581 : n ≤ 483851945581 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01624 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01625 n (by omega) (by omega)
  else
    if h_499991515981 : n ≤ 499991515981 then
      if h_492476044937 : n ≤ 492476044937 then
        if h_488761165931 : n ≤ 488761165931 then
          if h_486300303851 : n ≤ 486300303851 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01626 n (by omega) (by omega)
          else
            if h_487529167949 : n ≤ 487529167949 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01627 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01628 n (by omega) (by omega)
        else
          if h_489996306067 : n ≤ 489996306067 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01629 n (by omega) (by omega)
          else
            if h_491234596373 : n ≤ 491234596373 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01630 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01631 n (by omega) (by omega)
      else
        if h_496219421447 : n ≤ 496219421447 then
          if h_493720659863 : n ≤ 493720659863 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01632 n (by omega) (by omega)
          else
            if h_494968449307 : n ≤ 494968449307 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01633 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01634 n (by omega) (by omega)
        else
          if h_497473584383 : n ≤ 497473584383 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01635 n (by omega) (by omega)
          else
            if h_498730946509 : n ≤ 498730946509 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01636 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01637 n (by omega) (by omega)
    else
      if h_507622750567 : n ≤ 507622750567 then
        if h_503792550973 : n ≤ 503792550973 then
          if h_501255301081 : n ≤ 501255301081 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01638 n (by omega) (by omega)
          else
            if h_502522309937 : n ≤ 502522309937 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01639 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01640 n (by omega) (by omega)
        else
          if h_505066032587 : n ≤ 505066032587 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01641 n (by omega) (by omega)
          else
            if h_506342762911 : n ≤ 506342762911 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01642 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01643 n (by omega) (by omega)
      else
        if h_511482340337 : n ≤ 511482340337 then
          if h_508906003601 : n ≤ 508906003601 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01644 n (by omega) (by omega)
          else
            if h_510192530699 : n ≤ 510192530699 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01645 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01646 n (by omega) (by omega)
        else
          if h_514071840677 : n ≤ 514071840677 then
            if h_512775440839 : n ≤ 512775440839 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01647 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01648 n (by omega) (by omega)
          else
            if h_515371548353 : n ≤ 515371548353 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01649 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01650 n (by omega) (by omega)
