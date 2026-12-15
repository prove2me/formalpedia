-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp058
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:14:07.339664+00:00
-- url     : https://prove2.me/submissions/9558a20e-1027-46e8-89e8-8cd7be00a59c

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_56.hex_e7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02851
import Theorems.hex_d8.hex_5b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02852
import Theorems.hex_90.hex_e7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02853
import Theorems.hex_1f.hex_1c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02854
import Theorems.hex_5a.hex_c1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02855
import Theorems.hex_43.hex_7b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02856
import Theorems.hex_63.hex_6b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02857
import Theorems.hex_31.hex_12.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02858
import Theorems.hex_06.hex_23.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02859
import Theorems.hex_7c.hex_84.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02860
import Theorems.hex_a2.hex_53.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02861
import Theorems.hex_45.hex_bb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02862
import Theorems.hex_2a.hex_e9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02863
import Theorems.hex_77.hex_ea.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02864
import Theorems.hex_cd.hex_f0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02865
import Theorems.hex_02.hex_23.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02866
import Theorems.hex_70.hex_91.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02867
import Theorems.hex_73.hex_f8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02868
import Theorems.hex_48.hex_c9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02869
import Theorems.hex_ce.hex_a0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02870
import Theorems.hex_41.hex_cb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02871
import Theorems.hex_02.hex_1e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02872
import Theorems.hex_16.hex_a1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02873
import Theorems.hex_c5.hex_91.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02874
import Theorems.hex_a8.hex_f4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02875
import Theorems.hex_81.hex_b8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02876
import Theorems.hex_e0.hex_2d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02877
import Theorems.hex_2d.hex_8b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02878
import Theorems.hex_ca.hex_5d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02879
import Theorems.hex_d6.hex_66.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02880
import Theorems.hex_ed.hex_d9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02881
import Theorems.hex_22.hex_14.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02882
import Theorems.hex_a6.hex_3d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02883
import Theorems.hex_57.hex_58.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02884
import Theorems.hex_dc.hex_1d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02885
import Theorems.hex_e3.hex_f5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02886
import Theorems.hex_d1.hex_fe.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02887
import Theorems.hex_46.hex_6f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02888
import Theorems.hex_b7.hex_d3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02889
import Theorems.hex_9f.hex_e1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02890
import Theorems.hex_58.hex_3d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02891
import Theorems.hex_07.hex_d4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02892
import Theorems.hex_8e.hex_2a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02893
import Theorems.hex_3a.hex_07.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02894
import Theorems.hex_ac.hex_c9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02895
import Theorems.hex_a3.hex_17.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02896
import Theorems.hex_4e.hex_0c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02897
import Theorems.hex_1c.hex_2a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02898
import Theorems.hex_21.hex_c1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02899
import Theorems.hex_61.hex_c3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02900

theorem solution (n : Nat)
    (hn : 10473534734783 < n) (hupper : n <= 11851275819517) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_11141128710617 : n ≤ 11141128710617 then
    if h_10788834128983 : n ≤ 10788834128983 then
      if h_10630015474777 : n ≤ 10630015474777 then
        if h_10551485028311 : n ≤ 10551485028311 then
          if h_10499453969813 : n ≤ 10499453969813 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02851 n (by omega) (by omega)
          else
            if h_10525437347959 : n ≤ 10525437347959 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02852 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02853 n (by omega) (by omega)
        else
          if h_10577597169803 : n ≤ 10577597169803 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02854 n (by omega) (by omega)
          else
            if h_10603773931997 : n ≤ 10603773931997 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02855 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02856 n (by omega) (by omega)
      else
        if h_10709130391621 : n ≤ 10709130391621 then
          if h_10656321958463 : n ≤ 10656321958463 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02857 n (by omega) (by omega)
          else
            if h_10682693543677 : n ≤ 10682693543677 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02858 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02859 n (by omega) (by omega)
        else
          if h_10735632663827 : n ≤ 10735632663827 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02860 n (by omega) (by omega)
          else
            if h_10762200522181 : n ≤ 10762200522181 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02861 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02862 n (by omega) (by omega)
    else
      if h_10950025627031 : n ≤ 10950025627031 then
        if h_10869131069143 : n ≤ 10869131069143 then
          if h_10815533646941 : n ≤ 10815533646941 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02863 n (by omega) (by omega)
          else
            if h_10842299239159 : n ≤ 10842299239159 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02864 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02865 n (by omega) (by omega)
        else
          if h_10896029300839 : n ≤ 10896029300839 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02866 n (by omega) (by omega)
          else
            if h_10922994098561 : n ≤ 10922994098561 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02867 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02868 n (by omega) (by omega)
      else
        if h_11031522250283 : n ≤ 11031522250283 then
          if h_10977124051241 : n ≤ 10977124051241 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02869 n (by omega) (by omega)
          else
            if h_11004289537037 : n ≤ 11004289537037 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02870 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02871 n (by omega) (by omega)
        else
          if h_11086190024717 : n ≤ 11086190024717 then
            if h_11058822357293 : n ≤ 11058822357293 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02872 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02873 n (by omega) (by omega)
          else
            if h_11113625419961 : n ≤ 11113625419961 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02874 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02875 n (by omega) (by omega)
  else
    if h_11476525615787 : n ≤ 11476525615787 then
      if h_11307583695719 : n ≤ 11307583695719 then
        if h_11224047637139 : n ≤ 11224047637139 then
          if h_11168700064649 : n ≤ 11168700064649 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02876 n (by omega) (by omega)
          else
            if h_11196339650549 : n ≤ 11196339650549 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02877 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02878 n (by omega) (by omega)
        else
          if h_11251824193697 : n ≤ 11251824193697 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02879 n (by omega) (by omega)
          else
            if h_11279669489909 : n ≤ 11279669489909 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02880 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02881 n (by omega) (by omega)
      else
        if h_11391741479617 : n ≤ 11391741479617 then
          if h_11335566981979 : n ≤ 11335566981979 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02882 n (by omega) (by omega)
          else
            if h_11363619519467 : n ≤ 11363619519467 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02883 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02884 n (by omega) (by omega)
        else
          if h_11419933034161 : n ≤ 11419933034161 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02885 n (by omega) (by omega)
          else
            if h_11448194355401 : n ≤ 11448194355401 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02886 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02887 n (by omega) (by omega)
    else
      if h_11647991626993 : n ≤ 11647991626993 then
        if h_11561940766081 : n ≤ 11561940766081 then
          if h_11504926988689 : n ≤ 11504926988689 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02888 n (by omega) (by omega)
          else
            if h_11533398647539 : n ≤ 11533398647539 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02889 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02890 n (by omega) (by omega)
        else
          if h_11590553518969 : n ≤ 11590553518969 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02891 n (by omega) (by omega)
          else
            if h_11619237080833 : n ≤ 11619237080833 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02892 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02893 n (by omega) (by omega)
      else
        if h_11734682929687 : n ≤ 11734682929687 then
          if h_11676817333073 : n ≤ 11676817333073 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02894 n (by omega) (by omega)
          else
            if h_11705714375071 : n ≤ 11705714375071 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02895 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02896 n (by omega) (by omega)
        else
          if h_11792835284851 : n ≤ 11792835284851 then
            if h_11763723173737 : n ≤ 11763723173737 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02897 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02898 n (by omega) (by omega)
          else
            if h_11822019440731 : n ≤ 11822019440731 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02899 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02900 n (by omega) (by omega)
