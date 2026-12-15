-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp098
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:12:54.259601+00:00
-- url     : https://prove2.me/submissions/a81470c2-96c3-40e9-8486-e6eac495f748

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_ef.hex_94.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04851
import Theorems.hex_a0.hex_2b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04852
import Theorems.hex_b1.hex_c3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04853
import Theorems.hex_4c.hex_63.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04854
import Theorems.hex_6d.hex_2d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04855
import Theorems.hex_34.hex_52.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04856
import Theorems.hex_88.hex_4c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04857
import Theorems.hex_82.hex_e9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04858
import Theorems.hex_da.hex_42.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04859
import Theorems.hex_88.hex_c0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04860
import Theorems.hex_65.hex_c3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04861
import Theorems.hex_37.hex_14.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04862
import Theorems.hex_c7.hex_2a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04863
import Theorems.hex_c0.hex_7f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04864
import Theorems.hex_9c.hex_c5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04865
import Theorems.hex_17.hex_06.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04866
import Theorems.hex_db.hex_e8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04867
import Theorems.hex_a8.hex_a6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04868
import Theorems.hex_56.hex_69.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04869
import Theorems.hex_e4.hex_ca.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04870
import Theorems.hex_38.hex_7b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04871
import Theorems.hex_94.hex_93.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04872
import Theorems.hex_cb.hex_64.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04873
import Theorems.hex_19.hex_b3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04874
import Theorems.hex_31.hex_29.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04875
import Theorems.hex_c3.hex_7a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04876
import Theorems.hex_3b.hex_d2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04877
import Theorems.hex_2c.hex_4c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04878
import Theorems.hex_bb.hex_8a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04879
import Theorems.hex_98.hex_d7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04880
import Theorems.hex_c6.hex_ce.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04881
import Theorems.hex_ff.hex_ef.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04882
import Theorems.hex_eb.hex_3b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04883
import Theorems.hex_95.hex_c1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04884
import Theorems.hex_9c.hex_e3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04885
import Theorems.hex_be.hex_3b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04886
import Theorems.hex_31.hex_44.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04887
import Theorems.hex_7c.hex_40.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04888
import Theorems.hex_e3.hex_de.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04889
import Theorems.hex_42.hex_df.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04890
import Theorems.hex_27.hex_23.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04891
import Theorems.hex_cb.hex_29.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04892
import Theorems.hex_d7.hex_db.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04893
import Theorems.hex_d8.hex_c5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04894
import Theorems.hex_f2.hex_29.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04895
import Theorems.hex_45.hex_0e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04896
import Theorems.hex_f2.hex_e3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04897
import Theorems.hex_83.hex_92.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04898
import Theorems.hex_6c.hex_1d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04899
import Theorems.hex_01.hex_7f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04900

theorem solution (n : Nat)
    (hn : 2036672748741173 < n) (hupper : n <= 2345869641159829) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_2185806506961919 : n ≤ 2185806506961919 then
    if h_2106945476388787 : n ≤ 2106945476388787 then
      if h_2071513528167973 : n ≤ 2071513528167973 then
        if h_2054019400492403 : n ≤ 2054019400492403 then
          if h_2042438596690997 : n ≤ 2042438596690997 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04851 n (by omega) (by omega)
          else
            if h_2048220563876863 : n ≤ 2048220563876863 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04852 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04853 n (by omega) (by omega)
        else
          if h_2059834062960259 : n ≤ 2059834062960259 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04854 n (by omega) (by omega)
          else
            if h_2065665940130281 : n ≤ 2065665940130281 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04855 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04856 n (by omega) (by omega)
      else
        if h_2089153318518457 : n ≤ 2089153318518457 then
          if h_2077377219049729 : n ≤ 2077377219049729 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04857 n (by omega) (by omega)
          else
            if h_2083258418142787 : n ≤ 2083258418142787 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04858 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04859 n (by omega) (by omega)
        else
          if h_2095066899937001 : n ≤ 2095066899937001 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04860 n (by omega) (by omega)
          else
            if h_2100998186873057 : n ≤ 2100998186873057 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04861 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04862 n (by omega) (by omega)
    else
      if h_2142984048579103 : n ≤ 2142984048579103 then
        if h_2124890422964339 : n ≤ 2124890422964339 then
          if h_2112908982506779 : n ≤ 2112908982506779 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04863 n (by omega) (by omega)
          else
            if h_2118891235965607 : n ≤ 2118891235965607 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04864 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04865 n (by omega) (by omega)
        else
          if h_2130904458163171 : n ≤ 2130904458163171 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04866 n (by omega) (by omega)
          else
            if h_2136934391964481 : n ≤ 2136934391964481 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04867 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04868 n (by omega) (by omega)
      else
        if h_2161231274409871 : n ≤ 2161231274409871 then
          if h_2149047817084489 : n ≤ 2149047817084489 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04869 n (by omega) (by omega)
          else
            if h_2155131946736149 : n ≤ 2155131946736149 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04870 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04871 n (by omega) (by omega)
        else
          if h_2173484788501493 : n ≤ 2173484788501493 then
            if h_2167350303745069 : n ≤ 2167350303745069 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04872 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04873 n (by omega) (by omega)
          else
            if h_2179635314656411 : n ≤ 2179635314656411 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04874 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04875 n (by omega) (by omega)
  else
    if h_2261222523413881 : n ≤ 2261222523413881 then
      if h_2223196110868153 : n ≤ 2223196110868153 then
        if h_2204421906185417 : n ≤ 2204421906185417 then
          if h_2191995131101781 : n ≤ 2191995131101781 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04876 n (by omega) (by omega)
          else
            if h_2198199251391131 : n ≤ 2198199251391131 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04877 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04878 n (by omega) (by omega)
        else
          if h_2210663042975489 : n ≤ 2210663042975489 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04879 n (by omega) (by omega)
          else
            if h_2216919875121349 : n ≤ 2216919875121349 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04880 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04881 n (by omega) (by omega)
      else
        if h_2242127483720749 : n ≤ 2242127483720749 then
          if h_2229485560658569 : n ≤ 2229485560658569 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04882 n (by omega) (by omega)
          else
            if h_2235797610972907 : n ≤ 2235797610972907 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04883 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04884 n (by omega) (by omega)
        else
          if h_2248474079913623 : n ≤ 2248474079913623 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04885 n (by omega) (by omega)
          else
            if h_2254839618761057 : n ≤ 2254839618761057 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04886 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04887 n (by omega) (by omega)
    else
      if h_2299905645072487 : n ≤ 2299905645072487 then
        if h_2280481241461609 : n ≤ 2280481241461609 then
          if h_2267624546492117 : n ≤ 2267624546492117 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04888 n (by omega) (by omega)
          else
            if h_2274042862498723 : n ≤ 2274042862498723 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04889 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04890 n (by omega) (by omega)
        else
          if h_2286937707783341 : n ≤ 2286937707783341 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04891 n (by omega) (by omega)
          else
            if h_2293412398252853 : n ≤ 2293412398252853 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04892 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04893 n (by omega) (by omega)
      else
        if h_2319492369144409 : n ≤ 2319492369144409 then
          if h_2306416712095981 : n ≤ 2306416712095981 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04894 n (by omega) (by omega)
          else
            if h_2312943810856139 : n ≤ 2312943810856139 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04895 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04896 n (by omega) (by omega)
        else
          if h_2332644300692257 : n ≤ 2332644300692257 then
            if h_2326058960805109 : n ≤ 2326058960805109 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04897 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04898 n (by omega) (by omega)
          else
            if h_2339248428049867 : n ≤ 2339248428049867 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04899 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04900 n (by omega) (by omega)
