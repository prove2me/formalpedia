-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp064
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:14:07.156095+00:00
-- url     : https://prove2.me/submissions/b4052144-dfb2-48ac-982c-112e758ddb95

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_02.hex_ef.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03151
import Theorems.hex_9e.hex_66.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03152
import Theorems.hex_b5.hex_d9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03153
import Theorems.hex_8a.hex_f5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03154
import Theorems.hex_c9.hex_a5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03155
import Theorems.hex_82.hex_a7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03156
import Theorems.hex_e0.hex_51.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03157
import Theorems.hex_e4.hex_03.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03158
import Theorems.hex_ef.hex_b3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03159
import Theorems.hex_54.hex_77.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03160
import Theorems.hex_c0.hex_b4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03161
import Theorems.hex_6d.hex_77.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03162
import Theorems.hex_4b.hex_a3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03163
import Theorems.hex_f7.hex_25.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03164
import Theorems.hex_ca.hex_01.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03165
import Theorems.hex_9a.hex_ec.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03166
import Theorems.hex_df.hex_af.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03167
import Theorems.hex_8c.hex_90.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03168
import Theorems.hex_e1.hex_b2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03169
import Theorems.hex_11.hex_51.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03170
import Theorems.hex_a6.hex_1d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03171
import Theorems.hex_b7.hex_42.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03172
import Theorems.hex_92.hex_da.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03173
import Theorems.hex_42.hex_09.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03174
import Theorems.hex_13.hex_82.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03175
import Theorems.hex_0f.hex_71.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03176
import Theorems.hex_ca.hex_80.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03177
import Theorems.hex_7f.hex_8e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03178
import Theorems.hex_c7.hex_ab.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03179
import Theorems.hex_5a.hex_51.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03180
import Theorems.hex_30.hex_77.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03181
import Theorems.hex_1b.hex_ef.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03182
import Theorems.hex_ea.hex_89.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03183
import Theorems.hex_3b.hex_ae.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03184
import Theorems.hex_2b.hex_db.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03185
import Theorems.hex_da.hex_00.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03186
import Theorems.hex_f6.hex_85.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03187
import Theorems.hex_be.hex_5b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03188
import Theorems.hex_7b.hex_d2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03189
import Theorems.hex_01.hex_e3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03190
import Theorems.hex_ea.hex_bb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03191
import Theorems.hex_24.hex_8a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03192
import Theorems.hex_59.hex_07.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03193
import Theorems.hex_f3.hex_e8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03194
import Theorems.hex_44.hex_8e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03195
import Theorems.hex_f6.hex_8e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03196
import Theorems.hex_9d.hex_e0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03197
import Theorems.hex_8e.hex_ae.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03198
import Theorems.hex_11.hex_93.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03199
import Theorems.hex_f0.hex_cf.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03200

theorem solution (n : Nat)
    (hn : 21984887510237 < n) (hupper : n <= 24876889450507) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_23386227061033 : n ≤ 23386227061033 then
    if h_22646729179891 : n ≤ 22646729179891 then
      if h_22313354600083 : n ≤ 22313354600083 then
        if h_22148512159097 : n ≤ 22148512159097 then
          if h_22039294306333 : n ≤ 22039294306333 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03151 n (by omega) (by omega)
          else
            if h_22093835744927 : n ≤ 22093835744927 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03152 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03153 n (by omega) (by omega)
        else
          if h_22203323882933 : n ≤ 22203323882933 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03154 n (by omega) (by omega)
          else
            if h_22258271251331 : n ≤ 22258271251331 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03155 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03156 n (by omega) (by omega)
      else
        if h_22479423896201 : n ≤ 22479423896201 then
          if h_22368574265203 : n ≤ 22368574265203 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03157 n (by omega) (by omega)
          else
            if h_22423930584659 : n ≤ 22423930584659 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03158 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03159 n (by omega) (by omega)
        else
          if h_22535054539363 : n ≤ 22535054539363 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03160 n (by omega) (by omega)
          else
            if h_22590822853691 : n ≤ 22590822853691 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03161 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03162 n (by omega) (by omega)
    else
      if h_22985084571019 : n ≤ 22985084571019 then
        if h_22815279649181 : n ≤ 22815279649181 then
          if h_22702773859523 : n ≤ 22702773859523 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03163 n (by omega) (by omega)
          else
            if h_22758957234919 : n ≤ 22758957234919 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03164 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03165 n (by omega) (by omega)
        else
          if h_22871741446601 : n ≤ 22871741446601 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03166 n (by omega) (by omega)
          else
            if h_22928342971879 : n ≤ 22928342971879 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03167 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03168 n (by omega) (by omega)
      else
        if h_23156153282971 : n ≤ 23156153282971 then
          if h_23041966590941 : n ≤ 23041966590941 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03169 n (by omega) (by omega)
          else
            if h_23098989378833 : n ≤ 23098989378833 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03170 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03171 n (by omega) (by omega)
        else
          if h_23270905838293 : n ≤ 23270905838293 then
            if h_23213458652771 : n ≤ 23213458652771 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03172 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03173 n (by omega) (by omega)
          else
            if h_23328495190447 : n ≤ 23328495190447 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03174 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03175 n (by omega) (by omega)
  else
    if h_24090255206153 : n ≤ 24090255206153 then
      if h_23735630984183 : n ≤ 23735630984183 then
        if h_23560281314813 : n ≤ 23560281314813 then
          if h_23444101802783 : n ≤ 23444101802783 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03176 n (by omega) (by omega)
          else
            if h_23502119769229 : n ≤ 23502119769229 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03177 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03178 n (by omega) (by omega)
        else
          if h_23618586794903 : n ≤ 23618586794903 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03179 n (by omega) (by omega)
          else
            if h_23677036565647 : n ≤ 23677036565647 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03180 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03181 n (by omega) (by omega)
      else
        if h_23912285710457 : n ≤ 23912285710457 then
          if h_23794370408491 : n ≤ 23794370408491 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03182 n (by omega) (by omega)
          else
            if h_23853255197281 : n ≤ 23853255197281 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03183 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03184 n (by omega) (by omega)
        else
          if h_23971462308281 : n ≤ 23971462308281 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03185 n (by omega) (by omega)
          else
            if h_24030785352653 : n ≤ 24030785352653 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03186 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03187 n (by omega) (by omega)
    else
      if h_24450177721819 : n ≤ 24450177721819 then
        if h_24269549257501 : n ≤ 24269549257501 then
          if h_24149872231847 : n ≤ 24149872231847 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03188 n (by omega) (by omega)
          else
            if h_24209636793877 : n ≤ 24209636793877 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03189 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03190 n (by omega) (by omega)
        else
          if h_24329609988547 : n ≤ 24329609988547 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03191 n (by omega) (by omega)
          else
            if h_24389819353891 : n ≤ 24389819353891 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03192 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03193 n (by omega) (by omega)
      else
        if h_24632150531011 : n ≤ 24632150531011 then
          if h_24510685460593 : n ≤ 24510685460593 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03194 n (by omega) (by omega)
          else
            if h_24571342940119 : n ≤ 24571342940119 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03195 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03196 n (by omega) (by omega)
        else
          if h_24754217533237 : n ≤ 24754217533237 then
            if h_24693108604621 : n ≤ 24693108604621 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03197 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03198 n (by omega) (by omega)
          else
            if h_24815477690501 : n ≤ 24815477690501 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03199 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03200 n (by omega) (by omega)
