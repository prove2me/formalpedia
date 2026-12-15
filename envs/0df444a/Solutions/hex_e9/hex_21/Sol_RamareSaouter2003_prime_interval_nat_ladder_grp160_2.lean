-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp160
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:15:01.316654+00:00
-- url     : https://prove2.me/submissions/46025ccf-6535-4688-8164-d57d3a17c34e

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_68.hex_33.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07934
import Theorems.hex_5c.hex_ae.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07935
import Theorems.hex_2a.hex_ad.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07936
import Theorems.hex_d0.hex_07.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07937
import Theorems.hex_36.hex_e2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07938
import Theorems.hex_d0.hex_c4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07939
import Theorems.hex_1c.hex_94.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07940
import Theorems.hex_20.hex_7b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07941
import Theorems.hex_96.hex_57.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07942
import Theorems.hex_ab.hex_b1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07943
import Theorems.hex_f7.hex_d1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07944
import Theorems.hex_e5.hex_4c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07945
import Theorems.hex_21.hex_bf.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07946
import Theorems.hex_1e.hex_07.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07947
import Theorems.hex_18.hex_02.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07948
import Theorems.hex_45.hex_d9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07949
import Theorems.hex_b8.hex_e9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07950
import Theorems.hex_6e.hex_5c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07951
import Theorems.hex_9f.hex_bb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07952
import Theorems.hex_eb.hex_1f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07953
import Theorems.hex_1f.hex_5d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07954
import Theorems.hex_43.hex_2d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07955
import Theorems.hex_62.hex_43.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07956
import Theorems.hex_a4.hex_3d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07957
import Theorems.hex_3f.hex_16.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07958
import Theorems.hex_8e.hex_73.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07959
import Theorems.hex_0b.hex_bc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07960
import Theorems.hex_78.hex_5d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07961
import Theorems.hex_86.hex_af.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07962
import Theorems.hex_7f.hex_73.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07963
import Theorems.hex_4f.hex_0b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07964
import Theorems.hex_a1.hex_5f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07965
import Theorems.hex_a1.hex_14.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07966
import Theorems.hex_10.hex_1d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07967
import Theorems.hex_a7.hex_eb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07968
import Theorems.hex_45.hex_2b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07969
import Theorems.hex_31.hex_9e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07970
import Theorems.hex_50.hex_1f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07971
import Theorems.hex_10.hex_58.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07972
import Theorems.hex_cf.hex_8f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07973
import Theorems.hex_98.hex_5f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07974
import Theorems.hex_ac.hex_35.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07975
import Theorems.hex_7e.hex_c0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07976
import Theorems.hex_f5.hex_78.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07977
import Theorems.hex_0a.hex_a7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07978
import Theorems.hex_49.hex_85.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07979
import Theorems.hex_5f.hex_b8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07980
import Theorems.hex_9a.hex_ad.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07981
import Theorems.hex_19.hex_d0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07982

theorem solution (n : Nat)
    (hn : 12423819217158574193 < n) (hupper : n <= 14269908471619535531) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_13296097716121785079 : n ≤ 13296097716121785079 then
    if h_12852561050364074621 : n ≤ 12852561050364074621 then
      if h_12636371592163219841 : n ≤ 12636371592163219841 then
        if h_12529644732131093311 : n ≤ 12529644732131093311 then
          if h_12458994774103364083 : n ≤ 12458994774103364083 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07934 n (by omega) (by omega)
          else
            if h_12494269882603861951 : n ≤ 12494269882603861951 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07935 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07936 n (by omega) (by omega)
        else
          if h_12565119995144813263 : n ≤ 12565119995144813263 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07937 n (by omega) (by omega)
          else
            if h_12600695267165025623 : n ≤ 12600695267165025623 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07938 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07939 n (by omega) (by omega)
      else
        if h_12744007941607988509 : n ≤ 12744007941607988509 then
          if h_12672148992004158379 : n ≤ 12672148992004158379 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07940 n (by omega) (by omega)
          else
            if h_12708027668041088947 : n ≤ 12708027668041088947 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07941 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07942 n (by omega) (by omega)
        else
          if h_12780090135645087049 : n ≤ 12780090135645087049 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07943 n (by omega) (by omega)
          else
            if h_12816274424063981251 : n ≤ 12816274424063981251 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07944 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07945 n (by omega) (by omega)
    else
      if h_13072447653388755679 : n ≤ 13072447653388755679 then
        if h_12962038017572819957 : n ≤ 12962038017572819957 then
          if h_12888949846872418919 : n ≤ 12888949846872418919 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07946 n (by omega) (by omega)
          else
            if h_12925442162889206749 : n ≤ 12925442162889206749 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07947 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07948 n (by omega) (by omega)
        else
          if h_12998737523100101167 : n ≤ 12998737523100101167 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07949 n (by omega) (by omega)
          else
            if h_13035540561318041947 : n ≤ 13035540561318041947 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07950 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07951 n (by omega) (by omega)
      else
        if h_13183798643366000861 : n ≤ 13183798643366000861 then
          if h_13109459759414939507 : n ≤ 13109459759414939507 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07952 n (by omega) (by omega)
          else
            if h_13146576645556833793 : n ≤ 13146576645556833793 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07953 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07954 n (by omega) (by omega)
        else
          if h_13221125976639663301 : n ≤ 13221125976639663301 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07955 n (by omega) (by omega)
          else
            if h_13258558671240955217 : n ≤ 13258558671240955217 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07956 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07957 n (by omega) (by omega)
  else
    if h_13754941024823835169 : n ≤ 13754941024823835169 then
      if h_13523573045508834619 : n ≤ 13523573045508834619 then
        if h_13409353073711382559 : n ≤ 13409353073711382559 then
          if h_13333742753844783349 : n ≤ 13333742753844783349 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07958 n (by omega) (by omega)
          else
            if h_13371494314852619587 : n ≤ 13371494314852619587 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07959 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07960 n (by omega) (by omega)
        else
          if h_13447319073085848383 : n ≤ 13447319073085848383 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07961 n (by omega) (by omega)
          else
            if h_13485392336372726813 : n ≤ 13485392336372726813 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07962 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07963 n (by omega) (by omega)
      else
        if h_13638766462827484639 : n ≤ 13638766462827484639 then
          if h_13561862364334453753 : n ≤ 13561862364334453753 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07964 n (by omega) (by omega)
          else
            if h_13600259970344090819 : n ≤ 13600259970344090819 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07965 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07966 n (by omega) (by omega)
        else
          if h_13677381976939482079 : n ≤ 13677381976939482079 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07967 n (by omega) (by omega)
          else
            if h_13716106521272552009 : n ≤ 13716106521272552009 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07968 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07969 n (by omega) (by omega)
    else
      if h_13990267558134265439 : n ≤ 13990267558134265439 then
        if h_13872105279827823569 : n ≤ 13872105279827823569 then
          if h_13793885341905259271 : n ≤ 13793885341905259271 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07970 n (by omega) (by omega)
          else
            if h_13832940047632204507 : n ≤ 13832940047632204507 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07971 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07972 n (by omega) (by omega)
        else
          if h_13911381429361040333 : n ≤ 13911381429361040333 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07973 n (by omega) (by omega)
          else
            if h_13950768664891947179 : n ≤ 13950768664891947179 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07974 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07975 n (by omega) (by omega)
      else
        if h_14109436317755035963 : n ≤ 14109436317755035963 then
          if h_14029878106307549687 : n ≤ 14029878106307549687 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07976 n (by omega) (by omega)
          else
            if h_14069600989215101357 : n ≤ 14069600989215101357 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07977 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07978 n (by omega) (by omega)
        else
          if h_14189445604596342173 : n ≤ 14189445604596342173 then
            if h_14149384389793037663 : n ≤ 14149384389793037663 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07979 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07980 n (by omega) (by omega)
          else
            if h_14229620200543806427 : n ≤ 14229620200543806427 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07981 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07982 n (by omega) (by omega)
