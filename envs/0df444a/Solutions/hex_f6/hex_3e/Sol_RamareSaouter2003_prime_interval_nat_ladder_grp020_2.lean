-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp020
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:14:45.999782+00:00
-- url     : https://prove2.me/submissions/778a4d2f-8a96-4ded-a5ce-81b84d9dcf58

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_6f.hex_2f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00951
import Theorems.hex_63.hex_02.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00952
import Theorems.hex_d2.hex_c0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00953
import Theorems.hex_e3.hex_8d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00954
import Theorems.hex_a2.hex_d4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00955
import Theorems.hex_e6.hex_c0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00956
import Theorems.hex_4e.hex_78.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00957
import Theorems.hex_e8.hex_e9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00958
import Theorems.hex_0e.hex_d8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00959
import Theorems.hex_22.hex_74.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00960
import Theorems.hex_9f.hex_7b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00961
import Theorems.hex_34.hex_ec.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00962
import Theorems.hex_15.hex_5e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00963
import Theorems.hex_03.hex_a7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00964
import Theorems.hex_c0.hex_58.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00965
import Theorems.hex_b5.hex_d3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00966
import Theorems.hex_ca.hex_47.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00967
import Theorems.hex_67.hex_b4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00968
import Theorems.hex_c8.hex_75.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00969
import Theorems.hex_0e.hex_41.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00970
import Theorems.hex_9a.hex_6e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00971
import Theorems.hex_04.hex_e6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00972
import Theorems.hex_fc.hex_0f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00973
import Theorems.hex_3b.hex_e0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00974
import Theorems.hex_ec.hex_e9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00975
import Theorems.hex_61.hex_3b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00976
import Theorems.hex_95.hex_3d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00977
import Theorems.hex_9c.hex_bc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00978
import Theorems.hex_79.hex_70.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00979
import Theorems.hex_12.hex_32.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00980
import Theorems.hex_f0.hex_14.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00981
import Theorems.hex_2b.hex_8a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00982
import Theorems.hex_8d.hex_c2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00983
import Theorems.hex_fd.hex_ed.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00984
import Theorems.hex_d9.hex_fb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00985
import Theorems.hex_63.hex_24.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00986
import Theorems.hex_60.hex_84.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00987
import Theorems.hex_01.hex_60.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00988
import Theorems.hex_c9.hex_01.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00989
import Theorems.hex_25.hex_84.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00990
import Theorems.hex_da.hex_6a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00991
import Theorems.hex_b3.hex_dc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00992
import Theorems.hex_3e.hex_26.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00993
import Theorems.hex_fc.hex_7c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00994
import Theorems.hex_e8.hex_1e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00995
import Theorems.hex_39.hex_e4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00996
import Theorems.hex_4c.hex_7c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00997
import Theorems.hex_b2.hex_bb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00998
import Theorems.hex_fb.hex_85.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00999
import Theorems.hex_7a.hex_af.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01000

theorem solution (n : Nat)
    (hn : 90188138827 < n) (hupper : n <= 101332544893) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_95553572617 : n ≤ 95553572617 then
    if h_92724006527 : n ≤ 92724006527 then
      if h_91447086931 : n ≤ 91447086931 then
        if h_90815382611 : n ≤ 90815382611 then
          if h_90396726523 : n ≤ 90396726523 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00951 n (by omega) (by omega)
          else
            if h_90605807401 : n ≤ 90605807401 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00952 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00953 n (by omega) (by omega)
        else
          if h_91025453509 : n ≤ 91025453509 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00954 n (by omega) (by omega)
          else
            if h_91236021221 : n ≤ 91236021221 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00955 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00956 n (by omega) (by omega)
      else
        if h_92083283909 : n ≤ 92083283909 then
          if h_91658651837 : n ≤ 91658651837 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00957 n (by omega) (by omega)
          else
            if h_91870717019 : n ≤ 91870717019 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00958 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00959 n (by omega) (by omega)
        else
          if h_92296353673 : n ≤ 92296353673 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00960 n (by omega) (by omega)
          else
            if h_92509927453 : n ≤ 92509927453 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00961 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00962 n (by omega) (by omega)
    else
      if h_94019159951 : n ≤ 94019159951 then
        if h_93369287507 : n ≤ 93369287507 then
          if h_92938592081 : n ≤ 92938592081 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00963 n (by omega) (by omega)
          else
            if h_93153685307 : n ≤ 93153685307 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00964 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00965 n (by omega) (by omega)
        else
          if h_93585399811 : n ≤ 93585399811 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00966 n (by omega) (by omega)
          else
            if h_93802023577 : n ≤ 93802023577 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00967 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00968 n (by omega) (by omega)
      else
        if h_94673657081 : n ≤ 94673657081 then
          if h_94236810167 : n ≤ 94236810167 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00969 n (by omega) (by omega)
          else
            if h_94454975431 : n ≤ 94454975431 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00970 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00971 n (by omega) (by omega)
        else
          if h_95112574633 : n ≤ 95112574633 then
            if h_94892856431 : n ≤ 94892856431 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00972 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00973 n (by omega) (by omega)
          else
            if h_95332812931 : n ≤ 95332812931 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00974 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00975 n (by omega) (by omega)
  else
    if h_98243817407 : n ≤ 98243817407 then
      if h_96889150247 : n ≤ 96889150247 then
        if h_96218992501 : n ≤ 96218992501 then
          if h_95774854939 : n ≤ 95774854939 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00976 n (by omega) (by omega)
          else
            if h_95996661151 : n ≤ 95996661151 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00977 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00978 n (by omega) (by omega)
        else
          if h_96441850313 : n ≤ 96441850313 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00979 n (by omega) (by omega)
          else
            if h_96665235781 : n ≤ 96665235781 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00980 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00981 n (by omega) (by omega)
      else
        if h_97564080281 : n ≤ 97564080281 then
          if h_97113594997 : n ≤ 97113594997 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00982 n (by omega) (by omega)
          else
            if h_97338571181 : n ≤ 97338571181 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00983 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00984 n (by omega) (by omega)
        else
          if h_97790123531 : n ≤ 97790123531 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00985 n (by omega) (by omega)
          else
            if h_98016702083 : n ≤ 98016702083 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00986 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00987 n (by omega) (by omega)
    else
      if h_99617853113 : n ≤ 99617853113 then
        if h_98928396583 : n ≤ 98928396583 then
          if h_98471470771 : n ≤ 98471470771 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00988 n (by omega) (by omega)
          else
            if h_98699663423 : n ≤ 98699663423 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00989 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00990 n (by omega) (by omega)
        else
          if h_99157671779 : n ≤ 99157671779 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00991 n (by omega) (by omega)
          else
            if h_99387490193 : n ≤ 99387490193 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00992 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00993 n (by omega) (by omega)
      else
        if h_100329427343 : n ≤ 100329427343 then
          if h_99848761897 : n ≤ 99848761897 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00994 n (by omega) (by omega)
          else
            if h_100080217907 : n ≤ 100080217907 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00995 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00996 n (by omega) (by omega)
        else
          if h_100829727013 : n ≤ 100829727013 then
            if h_100579263193 : n ≤ 100579263193 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00997 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00998 n (by omega) (by omega)
          else
            if h_101080820389 : n ≤ 101080820389 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00999 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01000 n (by omega) (by omega)
