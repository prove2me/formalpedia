-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp042
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:14:23.926683+00:00
-- url     : https://prove2.me/submissions/94b80dae-9d80-4935-a916-7d1f82cad4e6

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_49.hex_a5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02051
import Theorems.hex_d1.hex_f5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02052
import Theorems.hex_3d.hex_8e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02053
import Theorems.hex_f0.hex_01.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02054
import Theorems.hex_7f.hex_73.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02055
import Theorems.hex_30.hex_c1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02056
import Theorems.hex_74.hex_1f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02057
import Theorems.hex_68.hex_fd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02058
import Theorems.hex_c6.hex_cf.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02059
import Theorems.hex_96.hex_a0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02060
import Theorems.hex_b1.hex_e1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02061
import Theorems.hex_81.hex_07.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02062
import Theorems.hex_3b.hex_ea.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02063
import Theorems.hex_1a.hex_0c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02064
import Theorems.hex_4e.hex_37.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02065
import Theorems.hex_31.hex_ff.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02066
import Theorems.hex_0e.hex_e2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02067
import Theorems.hex_04.hex_8e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02068
import Theorems.hex_da.hex_06.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02069
import Theorems.hex_78.hex_1e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02070
import Theorems.hex_b5.hex_69.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02071
import Theorems.hex_35.hex_91.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02072
import Theorems.hex_fd.hex_a7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02073
import Theorems.hex_41.hex_f1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02074
import Theorems.hex_9a.hex_d0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02075
import Theorems.hex_ed.hex_0c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02076
import Theorems.hex_3d.hex_6d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02077
import Theorems.hex_ca.hex_35.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02078
import Theorems.hex_27.hex_3c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02079
import Theorems.hex_e0.hex_aa.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02080
import Theorems.hex_a2.hex_d7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02081
import Theorems.hex_18.hex_2b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02082
import Theorems.hex_10.hex_ef.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02083
import Theorems.hex_fb.hex_06.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02084
import Theorems.hex_ae.hex_da.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02085
import Theorems.hex_65.hex_7c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02086
import Theorems.hex_02.hex_c1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02087
import Theorems.hex_fb.hex_9a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02088
import Theorems.hex_9a.hex_f8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02089
import Theorems.hex_78.hex_0b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02090
import Theorems.hex_f8.hex_f9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02091
import Theorems.hex_4b.hex_2f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02092
import Theorems.hex_58.hex_24.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02093
import Theorems.hex_79.hex_db.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02094
import Theorems.hex_99.hex_60.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02095
import Theorems.hex_d8.hex_3c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02096
import Theorems.hex_91.hex_2b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02097
import Theorems.hex_44.hex_b9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02098
import Theorems.hex_b6.hex_e4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02099
import Theorems.hex_e2.hex_c5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02100

theorem solution (n : Nat)
    (hn : 1424081223991 < n) (hupper : n <= 1616505218459) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_1517262413551 : n ≤ 1517262413551 then
    if h_1468075531513 : n ≤ 1468075531513 then
      if h_1445911976063 : n ≤ 1445911976063 then
        if h_1434955311929 : n ≤ 1434955311929 then
          if h_1427696783197 : n ≤ 1427696783197 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02051 n (by omega) (by omega)
          else
            if h_1431321471467 : n ≤ 1431321471467 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02052 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02053 n (by omega) (by omega)
        else
          if h_1438598327489 : n ≤ 1438598327489 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02054 n (by omega) (by omega)
          else
            if h_1442250541157 : n ≤ 1442250541157 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02055 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02056 n (by omega) (by omega)
      else
        if h_1456951839901 : n ≤ 1456951839901 then
          if h_1449582655357 : n ≤ 1449582655357 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02057 n (by omega) (by omega)
          else
            if h_1453262602219 : n ≤ 1453262602219 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02058 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02059 n (by omega) (by omega)
        else
          if h_1460650391803 : n ≤ 1460650391803 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02060 n (by omega) (by omega)
          else
            if h_1464358281019 : n ≤ 1464358281019 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02061 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02062 n (by omega) (by omega)
    else
      if h_1490576935781 : n ≤ 1490576935781 then
        if h_1479283684289 : n ≤ 1479283684289 then
          if h_1471802166491 : n ≤ 1471802166491 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02063 n (by omega) (by omega)
          else
            if h_1475538209507 : n ≤ 1475538209507 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02064 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02065 n (by omega) (by omega)
        else
          if h_1483038614419 : n ≤ 1483038614419 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02066 n (by omega) (by omega)
          else
            if h_1486803023633 : n ≤ 1486803023633 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02067 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02068 n (by omega) (by omega)
      else
        if h_1501955928511 : n ≤ 1501955928511 then
          if h_1494360374713 : n ≤ 1494360374713 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02069 n (by omega) (by omega)
          else
            if h_1498153364263 : n ≤ 1498153364263 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02070 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02071 n (by omega) (by omega)
        else
          if h_1509589877137 : n ≤ 1509589877137 then
            if h_1505768091463 : n ≤ 1505768091463 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02072 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02073 n (by omega) (by omega)
          else
            if h_1513421309801 : n ≤ 1513421309801 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02074 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02075 n (by omega) (by omega)
  else
    if h_1564118906827 : n ≤ 1564118906827 then
      if h_1540513494407 : n ≤ 1540513494407 then
        if h_1528843995017 : n ≤ 1528843995017 then
          if h_1521113212813 : n ≤ 1521113212813 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02076 n (by omega) (by omega)
          else
            if h_1524973731847 : n ≤ 1524973731847 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02077 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02078 n (by omega) (by omega)
        else
          if h_1532724026839 : n ≤ 1532724026839 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02079 n (by omega) (by omega)
          else
            if h_1536613851779 : n ≤ 1536613851779 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02080 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02081 n (by omega) (by omega)
      else
        if h_1552271575447 : n ≤ 1552271575447 then
          if h_1544422979329 : n ≤ 1544422979329 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02082 n (by omega) (by omega)
          else
            if h_1548342331463 : n ≤ 1548342331463 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02083 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02084 n (by omega) (by omega)
        else
          if h_1556210736011 : n ≤ 1556210736011 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02085 n (by omega) (by omega)
          else
            if h_1560159838177 : n ≤ 1560159838177 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02086 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02087 n (by omega) (by omega)
    else
      if h_1588084020587 : n ≤ 1588084020587 then
        if h_1576056162259 : n ≤ 1576056162259 then
          if h_1568087966987 : n ≤ 1568087966987 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02088 n (by omega) (by omega)
          else
            if h_1572067043747 : n ≤ 1572067043747 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02089 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02090 n (by omega) (by omega)
        else
          if h_1580055347753 : n ≤ 1580055347753 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02091 n (by omega) (by omega)
          else
            if h_1584064625399 : n ≤ 1584064625399 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02092 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02093 n (by omega) (by omega)
      else
        if h_1600203165469 : n ≤ 1600203165469 then
          if h_1592113558703 : n ≤ 1592113558703 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02094 n (by omega) (by omega)
          else
            if h_1596153265171 : n ≤ 1596153265171 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02095 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02096 n (by omega) (by omega)
        else
          if h_1608333650239 : n ≤ 1608333650239 then
            if h_1604263285277 : n ≤ 1604263285277 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02097 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02098 n (by omega) (by omega)
          else
            if h_1612414286047 : n ≤ 1612414286047 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02099 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02100 n (by omega) (by omega)
