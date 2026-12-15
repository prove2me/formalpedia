-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp100
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:15:56.26328+00:00
-- url     : https://prove2.me/submissions/c79f8fbe-7545-4051-90e6-a9e9ef38ae8d

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_55.hex_39.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04951
import Theorems.hex_60.hex_e5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04952
import Theorems.hex_da.hex_08.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04953
import Theorems.hex_07.hex_1c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04954
import Theorems.hex_98.hex_90.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04955
import Theorems.hex_03.hex_72.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04956
import Theorems.hex_44.hex_74.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04957
import Theorems.hex_8c.hex_b8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04958
import Theorems.hex_ee.hex_ef.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04959
import Theorems.hex_d3.hex_f4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04960
import Theorems.hex_c0.hex_43.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04961
import Theorems.hex_c6.hex_2a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04962
import Theorems.hex_90.hex_04.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04963
import Theorems.hex_a6.hex_85.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04964
import Theorems.hex_7d.hex_b2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04965
import Theorems.hex_08.hex_99.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04966
import Theorems.hex_81.hex_8d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04967
import Theorems.hex_e5.hex_d8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04968
import Theorems.hex_67.hex_e1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04969
import Theorems.hex_74.hex_be.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04970
import Theorems.hex_6e.hex_84.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04971
import Theorems.hex_85.hex_e2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04972
import Theorems.hex_df.hex_fb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04973
import Theorems.hex_98.hex_10.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04974
import Theorems.hex_b3.hex_77.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04975
import Theorems.hex_51.hex_47.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04976
import Theorems.hex_46.hex_4c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04977
import Theorems.hex_79.hex_3f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04978
import Theorems.hex_71.hex_37.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04979
import Theorems.hex_ee.hex_c2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04980
import Theorems.hex_66.hex_00.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04981
import Theorems.hex_17.hex_00.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04982
import Theorems.hex_6c.hex_19.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04983
import Theorems.hex_00.hex_4e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04984
import Theorems.hex_b1.hex_d9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04985
import Theorems.hex_22.hex_b8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04986
import Theorems.hex_05.hex_69.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04987
import Theorems.hex_d0.hex_c7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04988
import Theorems.hex_ea.hex_97.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04989
import Theorems.hex_bc.hex_3f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04990
import Theorems.hex_b9.hex_64.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04991
import Theorems.hex_c2.hex_c2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04992
import Theorems.hex_8a.hex_e0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04993
import Theorems.hex_9c.hex_a7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04994
import Theorems.hex_26.hex_06.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04995
import Theorems.hex_fa.hex_c2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04996
import Theorems.hex_fa.hex_d0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04997
import Theorems.hex_08.hex_20.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04998
import Theorems.hex_7e.hex_25.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04999
import Theorems.hex_b3.hex_1c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05000

theorem solution (n : Nat)
    (hn : 2701984647071959 < n) (hupper : n <= 3112164993040603) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_2899818166799293 : n ≤ 2899818166799293 then
    if h_2795199560787373 : n ≤ 2795199560787373 then
      if h_2748196505051539 : n ≤ 2748196505051539 then
        if h_2724992105966161 : n ≤ 2724992105966161 then
          if h_2709634114698067 : n ≤ 2709634114698067 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04951 n (by omega) (by omega)
          else
            if h_2717302629305941 : n ≤ 2717302629305941 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04952 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04953 n (by omega) (by omega)
        else
          if h_2732704155454979 : n ≤ 2732704155454979 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04954 n (by omega) (by omega)
          else
            if h_2740438524373079 : n ≤ 2740438524373079 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04955 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04956 n (by omega) (by omega)
      else
        if h_2771596041661831 : n ≤ 2771596041661831 then
          if h_2755971533884421 : n ≤ 2755971533884421 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04957 n (by omega) (by omega)
          else
            if h_2763773534632931 : n ≤ 2763773534632931 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04958 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04959 n (by omega) (by omega)
        else
          if h_2779440247952383 : n ≤ 2779440247952383 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04960 n (by omega) (by omega)
          else
            if h_2787309057300953 : n ≤ 2787309057300953 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04961 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04962 n (by omega) (by omega)
    else
      if h_2843001693506207 : n ≤ 2843001693506207 then
        if h_2818996391891503 : n ≤ 2818996391891503 then
          if h_2803107780168799 : n ≤ 2803107780168799 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04963 n (by omega) (by omega)
          else
            if h_2811039051220031 : n ≤ 2811039051220031 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04964 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04965 n (by omega) (by omega)
        else
          if h_2826975933248191 : n ≤ 2826975933248191 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04966 n (by omega) (by omega)
          else
            if h_2834977720847071 : n ≤ 2834977720847071 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04967 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04968 n (by omega) (by omega)
      else
        if h_2867212755303437 : n ≤ 2867212755303437 then
          if h_2851050460916731 : n ≤ 2851050460916731 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04969 n (by omega) (by omega)
          else
            if h_2859119692979783 : n ≤ 2859119692979783 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04970 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04971 n (by omega) (by omega)
        else
          if h_2883468630454849 : n ≤ 2883468630454849 then
            if h_2875328188922737 : n ≤ 2875328188922737 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04972 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04973 n (by omega) (by omega)
          else
            if h_2891632405311037 : n ≤ 2891632405311037 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04974 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04975 n (by omega) (by omega)
  else
    if h_2999871931905053 : n ≤ 2999871931905053 then
      if h_2949421721589631 : n ≤ 2949421721589631 then
        if h_2924514742109861 : n ≤ 2924514742109861 then
          if h_2908026283224541 : n ≤ 2908026283224541 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04976 n (by omega) (by omega)
          else
            if h_2916258854263723 : n ≤ 2916258854263723 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04977 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04978 n (by omega) (by omega)
        else
          if h_2932792697289341 : n ≤ 2932792697289341 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04979 n (by omega) (by omega)
          else
            if h_2941095690909847 : n ≤ 2941095690909847 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04980 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04981 n (by omega) (by omega)
      else
        if h_2974539899057179 : n ≤ 2974539899057179 then
          if h_2957771156503403 : n ≤ 2957771156503403 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04982 n (by omega) (by omega)
          else
            if h_2966143611327929 : n ≤ 2966143611327929 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04983 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04984 n (by omega) (by omega)
        else
          if h_2982960397086623 : n ≤ 2982960397086623 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04985 n (by omega) (by omega)
          else
            if h_2991404501831491 : n ≤ 2991404501831491 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04986 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04987 n (by omega) (by omega)
    else
      if h_3051186552281107 : n ≤ 3051186552281107 then
        if h_3025419840754397 : n ≤ 3025419840754397 then
          if h_3008365043651951 : n ≤ 3008365043651951 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04988 n (by omega) (by omega)
          else
            if h_3016879935453221 : n ≤ 3016879935453221 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04989 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04990 n (by omega) (by omega)
        else
          if h_3033984488751361 : n ≤ 3033984488751361 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04991 n (by omega) (by omega)
          else
            if h_3042572933811899 : n ≤ 3042572933811899 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04992 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04993 n (by omega) (by omega)
      else
        if h_3077172689224993 : n ≤ 3077172689224993 then
          if h_3059825291032001 : n ≤ 3059825291032001 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04994 n (by omega) (by omega)
          else
            if h_3068485878735337 : n ≤ 3068485878735337 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04995 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04996 n (by omega) (by omega)
        else
          if h_3094619298626279 : n ≤ 3094619298626279 then
            if h_3085884215536537 : n ≤ 3085884215536537 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04997 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04998 n (by omega) (by omega)
          else
            if h_3103378424980133 : n ≤ 3103378424980133 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04999 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05000 n (by omega) (by omega)
