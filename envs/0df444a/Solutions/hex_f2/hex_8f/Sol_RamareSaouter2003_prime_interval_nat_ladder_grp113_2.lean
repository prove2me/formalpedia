-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp113
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:15:35.418405+00:00
-- url     : https://prove2.me/submissions/6601dab6-48e5-434a-bf37-1d6370184ea1

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_54.hex_d9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05601
import Theorems.hex_9e.hex_74.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05602
import Theorems.hex_db.hex_5f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05603
import Theorems.hex_38.hex_83.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05604
import Theorems.hex_bf.hex_65.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05605
import Theorems.hex_74.hex_d9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05606
import Theorems.hex_75.hex_9c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05607
import Theorems.hex_b0.hex_be.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05608
import Theorems.hex_e6.hex_e0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05609
import Theorems.hex_1b.hex_49.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05610
import Theorems.hex_c7.hex_48.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05611
import Theorems.hex_47.hex_0e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05612
import Theorems.hex_2e.hex_4e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05613
import Theorems.hex_a1.hex_e0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05614
import Theorems.hex_f8.hex_5f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05615
import Theorems.hex_50.hex_c4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05616
import Theorems.hex_25.hex_cd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05617
import Theorems.hex_89.hex_03.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05618
import Theorems.hex_2d.hex_c0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05619
import Theorems.hex_3e.hex_23.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05620
import Theorems.hex_d4.hex_11.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05621
import Theorems.hex_41.hex_76.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05622
import Theorems.hex_c6.hex_d2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05623
import Theorems.hex_33.hex_e2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05624
import Theorems.hex_d7.hex_78.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05625
import Theorems.hex_70.hex_0a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05626
import Theorems.hex_17.hex_91.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05627
import Theorems.hex_9f.hex_03.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05628
import Theorems.hex_fb.hex_40.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05629
import Theorems.hex_4b.hex_fa.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05630
import Theorems.hex_a9.hex_33.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05631
import Theorems.hex_d2.hex_5e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05632
import Theorems.hex_e0.hex_a7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05633
import Theorems.hex_9d.hex_f0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05634
import Theorems.hex_f6.hex_43.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05635
import Theorems.hex_a5.hex_ea.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05636
import Theorems.hex_ca.hex_48.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05637
import Theorems.hex_c9.hex_af.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05638
import Theorems.hex_3b.hex_9e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05639
import Theorems.hex_6c.hex_f7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05640
import Theorems.hex_1d.hex_c8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05641
import Theorems.hex_87.hex_2a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05642
import Theorems.hex_88.hex_c2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05643
import Theorems.hex_5c.hex_2c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05644
import Theorems.hex_e1.hex_19.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05645
import Theorems.hex_36.hex_12.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05646
import Theorems.hex_e1.hex_05.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05647
import Theorems.hex_14.hex_59.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05648
import Theorems.hex_7e.hex_c5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05649
import Theorems.hex_ff.hex_c7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05650

theorem solution (n : Nat)
    (hn : 16970173954204477 < n) (hupper : n <= 19546801688263991) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_18212976887651869 : n ≤ 18212976887651869 then
    if h_17555756010339007 : n ≤ 17555756010339007 then
      if h_17260491587692387 : n ≤ 17260491587692387 then
        if h_17114717549666923 : n ≤ 17114717549666923 then
          if h_17018221643226697 : n ≤ 17018221643226697 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05601 n (by omega) (by omega)
          else
            if h_17066397869765599 : n ≤ 17066397869765599 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05602 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05603 n (by omega) (by omega)
        else
          if h_17163173127390569 : n ≤ 17163173127390569 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05604 n (by omega) (by omega)
          else
            if h_17211760175061241 : n ≤ 17211760175061241 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05605 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05606 n (by omega) (by omega)
      else
        if h_17407499155163473 : n ≤ 17407499155163473 then
          if h_17309358187571959 : n ≤ 17309358187571959 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05607 n (by omega) (by omega)
          else
            if h_17358358150270177 : n ≤ 17358358150270177 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05608 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05609 n (by omega) (by omega)
        else
          if h_17456783868942749 : n ≤ 17456783868942749 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05610 n (by omega) (by omega)
          else
            if h_17506203880486411 : n ≤ 17506203880486411 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05611 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05612 n (by omega) (by omega)
    else
      if h_17856082871857873 : n ≤ 17856082871857873 then
        if h_17705286372272039 : n ≤ 17705286372272039 then
          if h_17605456483883053 : n ≤ 17605456483883053 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05613 n (by omega) (by omega)
          else
            if h_17655299203984693 : n ≤ 17655299203984693 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05614 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05615 n (by omega) (by omega)
        else
          if h_17755402553968213 : n ≤ 17755402553968213 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05616 n (by omega) (by omega)
          else
            if h_17805672574751069 : n ≤ 17805672574751069 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05617 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05618 n (by omega) (by omega)
      else
        if h_18008175297861299 : n ≤ 18008175297861299 then
          if h_17906637493731893 : n ≤ 17906637493731893 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05619 n (by omega) (by omega)
          else
            if h_17957335134186001 : n ≤ 17957335134186001 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05620 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05621 n (by omega) (by omega)
        else
          if h_18110287084106143 : n ≤ 18110287084106143 then
            if h_18059159887964729 : n ≤ 18059159887964729 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05622 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05623 n (by omega) (by omega)
          else
            if h_18161561192948111 : n ≤ 18161561192948111 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05624 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05625 n (by omega) (by omega)
  else
    if h_18841477167588737 : n ≤ 18841477167588737 then
      if h_18524568706008913 : n ≤ 18524568706008913 then
        if h_18368113790688133 : n ≤ 18368113790688133 then
          if h_18264543369218261 : n ≤ 18264543369218261 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05626 n (by omega) (by omega)
          else
            if h_18316255579276981 : n ≤ 18316255579276981 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05627 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05628 n (by omega) (by omega)
        else
          if h_18420116427641083 : n ≤ 18420116427641083 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05629 n (by omega) (by omega)
          else
            if h_18472269228562243 : n ≤ 18472269228562243 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05630 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05631 n (by omega) (by omega)
      else
        if h_18682351947004927 : n ≤ 18682351947004927 then
          if h_18577012723278467 : n ≤ 18577012723278467 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05632 n (by omega) (by omega)
          else
            if h_18629607303573727 : n ≤ 18629607303573727 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05633 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05634 n (by omega) (by omega)
        else
          if h_18735244525857017 : n ≤ 18735244525857017 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05635 n (by omega) (by omega)
          else
            if h_18788289441938141 : n ≤ 18788289441938141 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05636 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05637 n (by omega) (by omega)
    else
      if h_19163804346198719 : n ≤ 19163804346198719 then
        if h_19001955100309801 : n ≤ 19001955100309801 then
          if h_18894820605572851 : n ≤ 18894820605572851 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05638 n (by omega) (by omega)
          else
            if h_18948308844756281 : n ≤ 18948308844756281 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05639 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05640 n (by omega) (by omega)
        else
          if h_19055751475398733 : n ≤ 19055751475398733 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05641 n (by omega) (by omega)
          else
            if h_19109700745298981 : n ≤ 19109700745298981 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05642 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05643 n (by omega) (by omega)
      else
        if h_19327024480032233 : n ≤ 19327024480032233 then
          if h_19218062624754481 : n ≤ 19218062624754481 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05644 n (by omega) (by omega)
          else
            if h_19272463959908827 : n ≤ 19272463959908827 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05645 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05646 n (by omega) (by omega)
        else
          if h_19436614465920647 : n ≤ 19436614465920647 then
            if h_19381741202920169 : n ≤ 19381741202920169 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05647 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05648 n (by omega) (by omega)
          else
            if h_19491642910029743 : n ≤ 19491642910029743 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05649 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05650 n (by omega) (by omega)
