-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp043
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:14:23.928967+00:00
-- url     : https://prove2.me/submissions/0d9801b8-0085-4104-92af-0d78b46931b6

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_0d.hex_79.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02101
import Theorems.hex_69.hex_e8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02102
import Theorems.hex_a4.hex_15.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02103
import Theorems.hex_26.hex_43.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02104
import Theorems.hex_25.hex_1e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02105
import Theorems.hex_89.hex_67.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02106
import Theorems.hex_75.hex_64.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02107
import Theorems.hex_cc.hex_28.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02108
import Theorems.hex_2b.hex_6d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02109
import Theorems.hex_ab.hex_3c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02110
import Theorems.hex_50.hex_02.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02111
import Theorems.hex_a7.hex_ad.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02112
import Theorems.hex_0f.hex_28.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02113
import Theorems.hex_9c.hex_e6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02114
import Theorems.hex_5a.hex_e8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02115
import Theorems.hex_5e.hex_9c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02116
import Theorems.hex_e9.hex_6f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02117
import Theorems.hex_f7.hex_95.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02118
import Theorems.hex_b0.hex_b4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02119
import Theorems.hex_e6.hex_b7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02120
import Theorems.hex_70.hex_40.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02121
import Theorems.hex_e6.hex_90.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02122
import Theorems.hex_f7.hex_6d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02123
import Theorems.hex_16.hex_85.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02124
import Theorems.hex_c8.hex_91.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02125
import Theorems.hex_12.hex_c4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02126
import Theorems.hex_43.hex_23.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02127
import Theorems.hex_99.hex_37.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02128
import Theorems.hex_02.hex_61.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02129
import Theorems.hex_54.hex_45.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02130
import Theorems.hex_2d.hex_28.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02131
import Theorems.hex_da.hex_b6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02132
import Theorems.hex_f5.hex_50.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02133
import Theorems.hex_a9.hex_d8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02134
import Theorems.hex_5d.hex_54.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02135
import Theorems.hex_88.hex_61.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02136
import Theorems.hex_26.hex_37.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02137
import Theorems.hex_9c.hex_1e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02138
import Theorems.hex_77.hex_0d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02139
import Theorems.hex_d9.hex_e6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02140
import Theorems.hex_c3.hex_9e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02141
import Theorems.hex_64.hex_29.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02142
import Theorems.hex_cc.hex_d9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02143
import Theorems.hex_7f.hex_78.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02144
import Theorems.hex_b3.hex_b8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02145
import Theorems.hex_ad.hex_3c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02146
import Theorems.hex_bc.hex_cc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02147
import Theorems.hex_fd.hex_3c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02148
import Theorems.hex_e8.hex_7e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02149
import Theorems.hex_5e.hex_1f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02150

theorem solution (n : Nat)
    (hn : 1616505218459 < n) (hupper : n <= 1834768879973) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_1722201640213 : n ≤ 1722201640213 then
    if h_1666409011103 : n ≤ 1666409011103 then
      if h_1641268492733 : n ≤ 1641268492733 then
        if h_1628840053937 : n ≤ 1628840053937 then
          if h_1620606473287 : n ≤ 1620606473287 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02101 n (by omega) (by omega)
          else
            if h_1624718076467 : n ≤ 1624718076467 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02102 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02103 n (by omega) (by omega)
        else
          if h_1632972431707 : n ≤ 1632972431707 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02104 n (by omega) (by omega)
          else
            if h_1637115235901 : n ≤ 1637115235901 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02105 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02106 n (by omega) (by omega)
      else
        if h_1653791241071 : n ≤ 1653791241071 then
          if h_1645432228369 : n ≤ 1645432228369 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02107 n (by omega) (by omega)
          else
            if h_1649606468971 : n ≤ 1649606468971 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02108 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02109 n (by omega) (by omega)
        else
          if h_1657986571187 : n ≤ 1657986571187 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02110 n (by omega) (by omega)
          else
            if h_1662192485687 : n ≤ 1662192485687 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02111 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02112 n (by omega) (by omega)
    else
      if h_1691932488443 : n ≤ 1691932488443 then
        if h_1679122519301 : n ≤ 1679122519301 then
          if h_1670636173907 : n ≤ 1670636173907 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02113 n (by omega) (by omega)
          else
            if h_1674874001131 : n ≤ 1674874001131 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02114 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02115 n (by omega) (by omega)
        else
          if h_1683381755291 : n ≤ 1683381755291 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02116 n (by omega) (by omega)
          else
            if h_1687651736041 : n ≤ 1687651736041 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02117 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02118 n (by omega) (by omega)
      else
        if h_1704839646239 : n ≤ 1704839646239 then
          if h_1696224039547 : n ≤ 1696224039547 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02119 n (by omega) (by omega)
          else
            if h_1700526416431 : n ≤ 1700526416431 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02120 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02121 n (by omega) (by omega)
        else
          if h_1713498773621 : n ≤ 1713498773621 then
            if h_1709163756191 : n ≤ 1709163756191 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02122 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02123 n (by omega) (by omega)
          else
            if h_1717844725819 : n ≤ 1717844725819 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02124 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02125 n (by omega) (by omega)
  else
    if h_1775349746747 : n ≤ 1775349746747 then
      if h_1748574878443 : n ≤ 1748574878443 then
        if h_1735338432211 : n ≤ 1735338432211 then
          if h_1726569544351 : n ≤ 1726569544351 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02126 n (by omega) (by omega)
          else
            if h_1730948465723 : n ≤ 1730948465723 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02127 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02128 n (by omega) (by omega)
        else
          if h_1739739471341 : n ≤ 1739739471341 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02129 n (by omega) (by omega)
          else
            if h_1744151610763 : n ≤ 1744151610763 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02130 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02131 n (by omega) (by omega)
      else
        if h_1761911730889 : n ≤ 1761911730889 then
          if h_1753009302377 : n ≤ 1753009302377 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02132 n (by omega) (by omega)
          else
            if h_1757454910531 : n ≤ 1757454910531 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02133 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02134 n (by omega) (by omega)
        else
          if h_1766379791573 : n ≤ 1766379791573 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02135 n (by omega) (by omega)
          else
            if h_1770859120753 : n ≤ 1770859120753 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02136 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02137 n (by omega) (by omega)
    else
      if h_1802532326687 : n ≤ 1802532326687 then
        if h_1788889689089 : n ≤ 1788889689089 then
          if h_1779851697863 : n ≤ 1779851697863 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02138 n (by omega) (by omega)
          else
            if h_1784365002491 : n ≤ 1784365002491 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02139 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02140 n (by omega) (by omega)
        else
          if h_1793425786237 : n ≤ 1793425786237 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02141 n (by omega) (by omega)
          else
            if h_1797973322527 : n ≤ 1797973322527 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02142 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02143 n (by omega) (by omega)
      else
        if h_1816278434081 : n ≤ 1816278434081 then
          if h_1807102827433 : n ≤ 1807102827433 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02144 n (by omega) (by omega)
          else
            if h_1811684853569 : n ≤ 1811684853569 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02145 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02146 n (by omega) (by omega)
        else
          if h_1825500374023 : n ≤ 1825500374023 then
            if h_1820883597919 : n ≤ 1820883597919 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02147 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02148 n (by omega) (by omega)
          else
            if h_1830128791681 : n ≤ 1830128791681 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02149 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02150 n (by omega) (by omega)
