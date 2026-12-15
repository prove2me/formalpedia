-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp080
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:13:32.383332+00:00
-- url     : https://prove2.me/submissions/99f0462c-0dc5-40a7-833d-1dfd8463c96a

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_06.hex_bd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03951
import Theorems.hex_a8.hex_78.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03952
import Theorems.hex_b7.hex_eb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03953
import Theorems.hex_e9.hex_ff.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03954
import Theorems.hex_49.hex_4b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03955
import Theorems.hex_6b.hex_fd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03956
import Theorems.hex_6f.hex_1a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03957
import Theorems.hex_f9.hex_cd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03958
import Theorems.hex_f8.hex_75.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03959
import Theorems.hex_9f.hex_25.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03960
import Theorems.hex_bc.hex_26.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03961
import Theorems.hex_84.hex_bc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03962
import Theorems.hex_75.hex_37.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03963
import Theorems.hex_89.hex_e8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03964
import Theorems.hex_d7.hex_75.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03965
import Theorems.hex_99.hex_5a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03966
import Theorems.hex_3b.hex_e9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03967
import Theorems.hex_ea.hex_0f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03968
import Theorems.hex_eb.hex_1d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03969
import Theorems.hex_db.hex_31.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03970
import Theorems.hex_67.hex_bf.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03971
import Theorems.hex_b2.hex_15.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03972
import Theorems.hex_f9.hex_69.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03973
import Theorems.hex_d4.hex_99.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03974
import Theorems.hex_c2.hex_da.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03975
import Theorems.hex_db.hex_5c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03976
import Theorems.hex_e9.hex_46.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03977
import Theorems.hex_a5.hex_7f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03978
import Theorems.hex_d3.hex_33.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03979
import Theorems.hex_2a.hex_b0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03980
import Theorems.hex_ca.hex_3d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03981
import Theorems.hex_cd.hex_e0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03982
import Theorems.hex_18.hex_b8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03983
import Theorems.hex_82.hex_12.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03984
import Theorems.hex_6b.hex_80.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03985
import Theorems.hex_78.hex_f9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03986
import Theorems.hex_a4.hex_ff.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03987
import Theorems.hex_82.hex_39.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03988
import Theorems.hex_6e.hex_9c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03989
import Theorems.hex_5a.hex_be.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03990
import Theorems.hex_76.hex_0e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03991
import Theorems.hex_fe.hex_57.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03992
import Theorems.hex_1d.hex_e5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03993
import Theorems.hex_dd.hex_1b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03994
import Theorems.hex_f4.hex_8f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03995
import Theorems.hex_b2.hex_3a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03996
import Theorems.hex_26.hex_1e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03997
import Theorems.hex_e4.hex_56.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03998
import Theorems.hex_01.hex_c1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03999
import Theorems.hex_30.hex_06.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04000

theorem solution (n : Nat)
    (hn : 160082286934001 < n) (hupper : n <= 184372641394199) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_171800233345969 : n ≤ 171800233345969 then
    if h_165603127411639 : n ≤ 165603127411639 then
      if h_162820072198123 : n ≤ 162820072198123 then
        if h_161445635603017 : n ≤ 161445635603017 then
          if h_160535384850937 : n ≤ 160535384850937 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03951 n (by omega) (by omega)
          else
            if h_160989909333703 : n ≤ 160989909333703 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03952 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03953 n (by omega) (by omega)
        else
          if h_161902718258761 : n ≤ 161902718258761 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03954 n (by omega) (by omega)
          else
            if h_162360727483853 : n ≤ 162360727483853 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03955 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03956 n (by omega) (by omega)
      else
        if h_164206076719837 : n ≤ 164206076719837 then
          if h_163280501196277 : n ≤ 163280501196277 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03957 n (by omega) (by omega)
          else
            if h_163742603772103 : n ≤ 163742603772103 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03958 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03959 n (by omega) (by omega)
        else
          if h_164670794458151 : n ≤ 164670794458151 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03960 n (by omega) (by omega)
          else
            if h_165135912240133 : n ≤ 165135912240133 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03961 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03962 n (by omega) (by omega)
    else
      if h_168434450624093 : n ≤ 168434450624093 then
        if h_167012506897793 : n ≤ 167012506897793 then
          if h_166071518375669 : n ≤ 166071518375669 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03963 n (by omega) (by omega)
          else
            if h_166541034240829 : n ≤ 166541034240829 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03964 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03965 n (by omega) (by omega)
        else
          if h_167485317947611 : n ≤ 167485317947611 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03966 n (by omega) (by omega)
          else
            if h_167959004490071 : n ≤ 167959004490071 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03967 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03968 n (by omega) (by omega)
      else
        if h_169868417221871 : n ≤ 169868417221871 then
          if h_168911192337281 : n ≤ 168911192337281 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03969 n (by omega) (by omega)
          else
            if h_169389127838279 : n ≤ 169389127838279 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03970 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03971 n (by omega) (by omega)
        else
          if h_170831561751743 : n ≤ 170831561751743 then
            if h_170349296918249 : n ≤ 170349296918249 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03972 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03973 n (by omega) (by omega)
          else
            if h_171315189362231 : n ≤ 171315189362231 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03974 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03975 n (by omega) (by omega)
  else
    if h_177725234695829 : n ≤ 177725234695829 then
      if h_174737699588789 : n ≤ 174737699588789 then
        if h_173263038189037 : n ≤ 173263038189037 then
          if h_172286621885347 : n ≤ 172286621885347 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03976 n (by omega) (by omega)
          else
            if h_172773959024837 : n ≤ 172773959024837 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03977 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03978 n (by omega) (by omega)
        else
          if h_173753545977877 : n ≤ 173753545977877 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03979 n (by omega) (by omega)
          else
            if h_174245011340993 : n ≤ 174245011340993 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03980 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03981 n (by omega) (by omega)
      else
        if h_176225407595323 : n ≤ 176225407595323 then
          if h_175232381601971 : n ≤ 175232381601971 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03982 n (by omega) (by omega)
          else
            if h_175728133222511 : n ≤ 175728133222511 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03983 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03984 n (by omega) (by omega)
        else
          if h_176724289209971 : n ≤ 176724289209971 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03985 n (by omega) (by omega)
          else
            if h_177223636497653 : n ≤ 177223636497653 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03986 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03987 n (by omega) (by omega)
    else
      if h_180763232794511 : n ≤ 180763232794511 then
        if h_179238217646659 : n ≤ 179238217646659 then
          if h_178227888474023 : n ≤ 178227888474023 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03988 n (by omega) (by omega)
          else
            if h_178732482370513 : n ≤ 178732482370513 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03989 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03990 n (by omega) (by omega)
        else
          if h_179744640455449 : n ≤ 179744640455449 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03991 n (by omega) (by omega)
          else
            if h_180253147831811 : n ≤ 180253147831811 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03992 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03993 n (by omega) (by omega)
      else
        if h_182300568848521 : n ≤ 182300568848521 then
          if h_181273527530327 : n ≤ 181273527530327 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03994 n (by omega) (by omega)
          else
            if h_181786024869643 : n ≤ 181786024869643 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03995 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03996 n (by omega) (by omega)
        else
          if h_183333869222839 : n ≤ 183333869222839 then
            if h_182816489254453 : n ≤ 182816489254453 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03997 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03998 n (by omega) (by omega)
          else
            if h_183852332706727 : n ≤ 183852332706727 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03999 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04000 n (by omega) (by omega)
