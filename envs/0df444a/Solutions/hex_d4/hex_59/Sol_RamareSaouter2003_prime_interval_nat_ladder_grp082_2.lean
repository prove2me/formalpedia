-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp082
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:13:32.210466+00:00
-- url     : https://prove2.me/submissions/ebb562bd-7393-4c88-bf8d-83a859c58ebd

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_d1.hex_99.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04051
import Theorems.hex_ab.hex_65.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04052
import Theorems.hex_7b.hex_3f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04053
import Theorems.hex_e2.hex_5d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04054
import Theorems.hex_9b.hex_cb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04055
import Theorems.hex_86.hex_36.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04056
import Theorems.hex_00.hex_d6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04057
import Theorems.hex_4f.hex_fd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04058
import Theorems.hex_2a.hex_25.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04059
import Theorems.hex_70.hex_c1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04060
import Theorems.hex_ea.hex_8f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04061
import Theorems.hex_38.hex_14.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04062
import Theorems.hex_58.hex_d3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04063
import Theorems.hex_dd.hex_a8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04064
import Theorems.hex_b4.hex_33.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04065
import Theorems.hex_9b.hex_5d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04066
import Theorems.hex_9a.hex_22.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04067
import Theorems.hex_a3.hex_f6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04068
import Theorems.hex_d5.hex_76.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04069
import Theorems.hex_11.hex_e9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04070
import Theorems.hex_29.hex_1b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04071
import Theorems.hex_b6.hex_e5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04072
import Theorems.hex_00.hex_28.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04073
import Theorems.hex_01.hex_35.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04074
import Theorems.hex_c1.hex_82.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04075
import Theorems.hex_d4.hex_cf.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04076
import Theorems.hex_60.hex_d5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04077
import Theorems.hex_3d.hex_cf.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04078
import Theorems.hex_05.hex_43.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04079
import Theorems.hex_6e.hex_48.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04080
import Theorems.hex_c8.hex_18.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04081
import Theorems.hex_ec.hex_a9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04082
import Theorems.hex_67.hex_4a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04083
import Theorems.hex_a6.hex_25.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04084
import Theorems.hex_53.hex_0f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04085
import Theorems.hex_b8.hex_6b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04086
import Theorems.hex_f4.hex_84.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04087
import Theorems.hex_00.hex_91.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04088
import Theorems.hex_8b.hex_f2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04089
import Theorems.hex_7e.hex_c7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04090
import Theorems.hex_02.hex_2d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04091
import Theorems.hex_95.hex_cb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04092
import Theorems.hex_ea.hex_37.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04093
import Theorems.hex_3a.hex_9d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04094
import Theorems.hex_f6.hex_1b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04095
import Theorems.hex_d7.hex_b3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04096
import Theorems.hex_b9.hex_95.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04097
import Theorems.hex_1c.hex_96.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04098
import Theorems.hex_69.hex_ee.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04099
import Theorems.hex_9d.hex_5d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04100

theorem solution (n : Nat)
    (hn : 212343815514223 < n) (hupper : n <= 244566045604369) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_227886969636437 : n ≤ 227886969636437 then
    if h_219667010417399 : n ≤ 219667010417399 then
      if h_215974756465003 : n ≤ 215974756465003 then
        if h_214151164475933 : n ≤ 214151164475933 then
          if h_212944986255577 : n ≤ 212944986255577 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04051 n (by omega) (by omega)
          else
            if h_213547416340211 : n ≤ 213547416340211 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04052 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04053 n (by omega) (by omega)
        else
          if h_214757437492883 : n ≤ 214757437492883 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04054 n (by omega) (by omega)
          else
            if h_215365211963423 : n ≤ 215365211963423 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04055 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04056 n (by omega) (by omega)
      else
        if h_217813636386037 : n ≤ 217813636386037 then
          if h_216586163767663 : n ≤ 216586163767663 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04057 n (by omega) (by omega)
          else
            if h_217199171515609 : n ≤ 217199171515609 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04058 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04059 n (by omega) (by omega)
        else
          if h_218429234412707 : n ≤ 218429234412707 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04060 n (by omega) (by omega)
          else
            if h_219046915330609 : n ≤ 219046915330609 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04061 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04062 n (by omega) (by omega)
    else
      if h_223422692907677 : n ≤ 223422692907677 then
        if h_221537016554261 : n ≤ 221537016554261 then
          if h_220288782269081 : n ≤ 220288782269081 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04063 n (by omega) (by omega)
          else
            if h_220912355029427 : n ≤ 220912355029427 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04064 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04065 n (by omega) (by omega)
        else
          if h_222163694041973 : n ≤ 222163694041973 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04066 n (by omega) (by omega)
          else
            if h_222791942302133 : n ≤ 222791942302133 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04067 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04068 n (by omega) (by omega)
      else
        if h_225324945735191 : n ≤ 225324945735191 then
          if h_224055142737683 : n ≤ 224055142737683 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04069 n (by omega) (by omega)
          else
            if h_224689025716367 : n ≤ 224689025716367 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04070 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04071 n (by omega) (by omega)
        else
          if h_226602551704559 : n ≤ 226602551704559 then
            if h_225962906514061 : n ≤ 225962906514061 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04072 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04073 n (by omega) (by omega)
          else
            if h_227243793490229 : n ≤ 227243793490229 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04074 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04075 n (by omega) (by omega)
  else
    if h_235746899042903 : n ≤ 235746899042903 then
      if h_231783560624963 : n ≤ 231783560624963 then
        if h_229827316229117 : n ≤ 229827316229117 then
          if h_228531628529299 : n ≤ 228531628529299 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04076 n (by omega) (by omega)
          else
            if h_229178590680437 : n ≤ 229178590680437 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04077 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04078 n (by omega) (by omega)
        else
          if h_230477990707301 : n ≤ 230477990707301 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04079 n (by omega) (by omega)
          else
            if h_231129554234087 : n ≤ 231129554234087 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04080 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04081 n (by omega) (by omega)
      else
        if h_233757208136747 : n ≤ 233757208136747 then
          if h_232439710523509 : n ≤ 232439710523509 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04082 n (by omega) (by omega)
          else
            if h_233097703685479 : n ≤ 233097703685479 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04083 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04084 n (by omega) (by omega)
        else
          if h_234418256146409 : n ≤ 234418256146409 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04085 n (by omega) (by omega)
          else
            if h_235081863456101 : n ≤ 235081863456101 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04086 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04087 n (by omega) (by omega)
    else
      if h_239775423167821 : n ≤ 239775423167821 then
        if h_237752917898039 : n ≤ 237752917898039 then
          if h_236414197513783 : n ≤ 236414197513783 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04088 n (by omega) (by omega)
          else
            if h_237081667691917 : n ≤ 237081667691917 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04089 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04090 n (by omega) (by omega)
        else
          if h_238425455027503 : n ≤ 238425455027503 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04091 n (by omega) (by omega)
          else
            if h_239100489676973 : n ≤ 239100489676973 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04092 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04093 n (by omega) (by omega)
      else
        if h_241816045827397 : n ≤ 241816045827397 then
          if h_240453512835971 : n ≤ 240453512835971 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04094 n (by omega) (by omega)
          else
            if h_241133521719163 : n ≤ 241133521719163 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04095 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04096 n (by omega) (by omega)
        else
          if h_243187074935551 : n ≤ 243187074935551 then
            if h_242500499387891 : n ≤ 242500499387891 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04097 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04098 n (by omega) (by omega)
          else
            if h_243875588084587 : n ≤ 243875588084587 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04099 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04100 n (by omega) (by omega)
