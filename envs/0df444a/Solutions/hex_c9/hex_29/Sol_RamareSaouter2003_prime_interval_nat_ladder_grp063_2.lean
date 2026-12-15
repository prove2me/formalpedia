-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp063
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:14:07.232085+00:00
-- url     : https://prove2.me/submissions/ef2c0aa6-aa40-434a-89be-b05e05ec6ed6

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_90.hex_e8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03101
import Theorems.hex_2b.hex_db.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03102
import Theorems.hex_be.hex_d7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03103
import Theorems.hex_5c.hex_3d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03104
import Theorems.hex_42.hex_cf.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03105
import Theorems.hex_84.hex_b2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03106
import Theorems.hex_c0.hex_6b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03107
import Theorems.hex_3b.hex_55.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03108
import Theorems.hex_31.hex_dd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03109
import Theorems.hex_69.hex_de.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03110
import Theorems.hex_fb.hex_53.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03111
import Theorems.hex_14.hex_b0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03112
import Theorems.hex_92.hex_16.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03113
import Theorems.hex_4d.hex_8c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03114
import Theorems.hex_21.hex_14.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03115
import Theorems.hex_ae.hex_cc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03116
import Theorems.hex_06.hex_a4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03117
import Theorems.hex_b7.hex_56.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03118
import Theorems.hex_3d.hex_12.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03119
import Theorems.hex_c3.hex_d4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03120
import Theorems.hex_a4.hex_c0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03121
import Theorems.hex_9b.hex_98.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03122
import Theorems.hex_0d.hex_40.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03123
import Theorems.hex_90.hex_fe.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03124
import Theorems.hex_73.hex_23.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03125
import Theorems.hex_bc.hex_8e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03126
import Theorems.hex_bb.hex_a9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03127
import Theorems.hex_e4.hex_e8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03128
import Theorems.hex_1a.hex_71.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03129
import Theorems.hex_be.hex_91.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03130
import Theorems.hex_71.hex_b9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03131
import Theorems.hex_c8.hex_66.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03132
import Theorems.hex_a9.hex_ba.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03133
import Theorems.hex_2f.hex_dc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03134
import Theorems.hex_08.hex_d0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03135
import Theorems.hex_81.hex_37.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03136
import Theorems.hex_52.hex_5d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03137
import Theorems.hex_bb.hex_a4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03138
import Theorems.hex_15.hex_77.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03139
import Theorems.hex_3e.hex_53.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03140
import Theorems.hex_6f.hex_60.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03141
import Theorems.hex_3f.hex_62.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03142
import Theorems.hex_1e.hex_9d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03143
import Theorems.hex_e2.hex_e0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03144
import Theorems.hex_e5.hex_d5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03145
import Theorems.hex_4f.hex_0b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03146
import Theorems.hex_e0.hex_1b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03147
import Theorems.hex_13.hex_71.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03148
import Theorems.hex_36.hex_69.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03149
import Theorems.hex_93.hex_64.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03150

theorem solution (n : Nat)
    (hn : 19429088181631 < n) (hupper : n <= 21984887510237) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_20667518430761 : n ≤ 20667518430761 then
    if h_20013989066821 : n ≤ 20013989066821 then
      if h_19719370132981 : n ≤ 19719370132981 then
        if h_19573691046713 : n ≤ 19573691046713 then
          if h_19477170048541 : n ≤ 19477170048541 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03101 n (by omega) (by omega)
          else
            if h_19525370905409 : n ≤ 19525370905409 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03102 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03103 n (by omega) (by omega)
        else
          if h_19622130767749 : n ≤ 19622130767749 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03104 n (by omega) (by omega)
          else
            if h_19670690364229 : n ≤ 19670690364229 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03105 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03106 n (by omega) (by omega)
      else
        if h_19866133449671 : n ≤ 19866133449671 then
          if h_19768170371281 : n ≤ 19768170371281 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03107 n (by omega) (by omega)
          else
            if h_19817091377311 : n ≤ 19817091377311 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03108 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03109 n (by omega) (by omega)
        else
          if h_19915296888479 : n ≤ 19915296888479 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03110 n (by omega) (by omega)
          else
            if h_19964581993831 : n ≤ 19964581993831 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03111 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03112 n (by omega) (by omega)
    else
      if h_20313009779861 : n ≤ 20313009779861 then
        if h_20162945113217 : n ≤ 20162945113217 then
          if h_20063518409219 : n ≤ 20063518409219 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03113 n (by omega) (by omega)
          else
            if h_20113170323387 : n ≤ 20113170323387 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03114 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03115 n (by omega) (by omega)
        else
          if h_20212843082587 : n ≤ 20212843082587 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03116 n (by omega) (by omega)
          else
            if h_20262864536287 : n ≤ 20262864536287 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03117 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03118 n (by omega) (by omega)
      else
        if h_20464191317111 : n ≤ 20464191317111 then
          if h_20363279119639 : n ≤ 20363279119639 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03119 n (by omega) (by omega)
          else
            if h_20413672862753 : n ≤ 20413672862753 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03120 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03121 n (by omega) (by omega)
        else
          if h_20565603594817 : n ≤ 20565603594817 then
            if h_20514834791377 : n ≤ 20514834791377 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03122 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03123 n (by omega) (by omega)
          else
            if h_20616498037547 : n ≤ 20616498037547 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03124 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03125 n (by omega) (by omega)
  else
    if h_21289701505837 : n ≤ 21289701505837 then
      if h_20976303255433 : n ≤ 20976303255433 then
        if h_20821338432931 : n ≤ 20821338432931 then
          if h_20718665085977 : n ≤ 20718665085977 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03126 n (by omega) (by omega)
          else
            if h_20769938315509 : n ≤ 20769938315509 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03127 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03128 n (by omega) (by omega)
        else
          if h_20872865752073 : n ≤ 20872865752073 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03129 n (by omega) (by omega)
          else
            if h_20924520587681 : n ≤ 20924520587681 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03130 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03131 n (by omega) (by omega)
      else
        if h_21132421418393 : n ≤ 21132421418393 then
          if h_21028214071489 : n ≤ 21028214071489 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03132 n (by omega) (by omega)
          else
            if h_21080253353219 : n ≤ 21080253353219 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03133 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03134 n (by omega) (by omega)
        else
          if h_21184718585773 : n ≤ 21184718585773 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03135 n (by omega) (by omega)
          else
            if h_21237145174877 : n ≤ 21237145174877 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03136 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03137 n (by omega) (by omega)
    else
      if h_21607782109811 : n ≤ 21607782109811 then
        if h_21448152165763 : n ≤ 21448152165763 then
          if h_21342387899999 : n ≤ 21342387899999 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03138 n (by omega) (by omega)
          else
            if h_21395204679061 : n ≤ 21395204679061 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03139 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03140 n (by omega) (by omega)
        else
          if h_21501230683423 : n ≤ 21501230683423 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03141 n (by omega) (by omega)
          else
            if h_21554440556437 : n ≤ 21554440556437 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03142 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03143 n (by omega) (by omega)
      else
        if h_21768600115303 : n ≤ 21768600115303 then
          if h_21661255669531 : n ≤ 21661255669531 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03144 n (by omega) (by omega)
          else
            if h_21714861562193 : n ≤ 21714861562193 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03145 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03146 n (by omega) (by omega)
        else
          if h_21876476516863 : n ≤ 21876476516863 then
            if h_21822471657187 : n ≤ 21822471657187 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03147 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03148 n (by omega) (by omega)
          else
            if h_21930615024299 : n ≤ 21930615024299 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03149 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03150 n (by omega) (by omega)
