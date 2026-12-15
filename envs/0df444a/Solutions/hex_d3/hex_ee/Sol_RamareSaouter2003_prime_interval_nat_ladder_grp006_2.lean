-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp006
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:12:54.239642+00:00
-- url     : https://prove2.me/submissions/561d8f71-efb6-4f59-bcdd-2f7a33c963a8

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_95.hex_76.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00251
import Theorems.hex_0b.hex_7e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00252
import Theorems.hex_5b.hex_ee.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00253
import Theorems.hex_f7.hex_7b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00254
import Theorems.hex_74.hex_1d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00255
import Theorems.hex_bc.hex_e2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00256
import Theorems.hex_66.hex_4e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00257
import Theorems.hex_5a.hex_c0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00258
import Theorems.hex_f5.hex_66.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00259
import Theorems.hex_32.hex_9c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00260
import Theorems.hex_0b.hex_68.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00261
import Theorems.hex_96.hex_e9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00262
import Theorems.hex_2f.hex_bb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00263
import Theorems.hex_41.hex_c1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00264
import Theorems.hex_a6.hex_cc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00265
import Theorems.hex_2a.hex_6a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00266
import Theorems.hex_97.hex_15.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00267
import Theorems.hex_aa.hex_23.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00268
import Theorems.hex_34.hex_3e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00269
import Theorems.hex_65.hex_7b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00270
import Theorems.hex_4c.hex_ce.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00271
import Theorems.hex_a7.hex_42.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00272
import Theorems.hex_3a.hex_be.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00273
import Theorems.hex_c6.hex_91.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00274
import Theorems.hex_84.hex_94.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00275
import Theorems.hex_5e.hex_1b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00276
import Theorems.hex_dd.hex_f1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00277
import Theorems.hex_76.hex_a9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00278
import Theorems.hex_4d.hex_ad.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00279
import Theorems.hex_d0.hex_8c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00280
import Theorems.hex_17.hex_6b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00281
import Theorems.hex_eb.hex_58.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00282
import Theorems.hex_da.hex_b4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00283
import Theorems.hex_3a.hex_f9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00284
import Theorems.hex_47.hex_09.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00285
import Theorems.hex_79.hex_0a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00286
import Theorems.hex_56.hex_1c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00287
import Theorems.hex_0b.hex_ce.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00288
import Theorems.hex_ca.hex_a7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00289
import Theorems.hex_0b.hex_95.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00290
import Theorems.hex_77.hex_47.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00291
import Theorems.hex_5a.hex_f0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00292
import Theorems.hex_e1.hex_ae.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00293
import Theorems.hex_cf.hex_ff.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00294
import Theorems.hex_be.hex_14.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00295
import Theorems.hex_14.hex_c4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00296
import Theorems.hex_c3.hex_17.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00297
import Theorems.hex_a2.hex_f2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00298
import Theorems.hex_8c.hex_91.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00299
import Theorems.hex_9d.hex_16.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00300

theorem solution (n : Nat)
    (hn : 18481081387 < n) (hupper : n <= 20638678393) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_19528776587 : n ≤ 19528776587 then
    if h_18976445881 : n ≤ 18976445881 then
      if h_18727052467 : n ≤ 18727052467 then
        if h_18603642227 : n ≤ 18603642227 then
          if h_18521840983 : n ≤ 18521840983 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00251 n (by omega) (by omega)
          else
            if h_18562694533 : n ≤ 18562694533 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00252 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00253 n (by omega) (by omega)
        else
          if h_18644684257 : n ≤ 18644684257 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00254 n (by omega) (by omega)
          else
            if h_18685820957 : n ≤ 18685820957 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00255 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00256 n (by omega) (by omega)
      else
        if h_18851318257 : n ≤ 18851318257 then
          if h_18768378997 : n ≤ 18768378997 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00257 n (by omega) (by omega)
          else
            if h_18809800897 : n ≤ 18809800897 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00258 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00259 n (by omega) (by omega)
        else
          if h_18892931411 : n ≤ 18892931411 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00260 n (by omega) (by omega)
          else
            if h_18934640537 : n ≤ 18934640537 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00261 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00262 n (by omega) (by omega)
    else
      if h_19229311379 : n ≤ 19229311379 then
        if h_19102441447 : n ≤ 19102441447 then
          if h_19018347683 : n ≤ 19018347683 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00263 n (by omega) (by omega)
          else
            if h_19060346159 : n ≤ 19060346159 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00264 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00265 n (by omega) (by omega)
        else
          if h_19144633973 : n ≤ 19144633973 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00266 n (by omega) (by omega)
          else
            if h_19186923869 : n ≤ 19186923869 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00267 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00268 n (by omega) (by omega)
      else
        if h_19357061797 : n ≤ 19357061797 then
          if h_19271796721 : n ≤ 19271796721 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00269 n (by omega) (by omega)
          else
            if h_19314380131 : n ≤ 19314380131 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00270 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00271 n (by omega) (by omega)
        else
          if h_19442721157 : n ≤ 19442721157 then
            if h_19399842083 : n ≤ 19399842083 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00272 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00273 n (by omega) (by omega)
          else
            if h_19485699229 : n ≤ 19485699229 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00274 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00275 n (by omega) (by omega)
  else
    if h_20053534289 : n ≤ 20053534289 then
      if h_19789338433 : n ≤ 19789338433 then
        if h_19658606551 : n ≤ 19658606551 then
          if h_19571953439 : n ≤ 19571953439 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00276 n (by omega) (by omega)
          else
            if h_19615229983 : n ≤ 19615229983 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00277 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00278 n (by omega) (by omega)
        else
          if h_19702083259 : n ≤ 19702083259 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00279 n (by omega) (by omega)
          else
            if h_19745660509 : n ≤ 19745660509 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00280 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00281 n (by omega) (by omega)
      else
        if h_19920978809 : n ≤ 19920978809 then
          if h_19833117307 : n ≤ 19833117307 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00282 n (by omega) (by omega)
          else
            if h_19876997297 : n ≤ 19876997297 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00283 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00284 n (by omega) (by omega)
        else
          if h_19965061993 : n ≤ 19965061993 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00285 n (by omega) (by omega)
          else
            if h_20009247047 : n ≤ 20009247047 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00286 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00287 n (by omega) (by omega)
    else
      if h_20321417107 : n ≤ 20321417107 then
        if h_20187011549 : n ≤ 20187011549 then
          if h_20097923981 : n ≤ 20097923981 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00288 n (by omega) (by omega)
          else
            if h_20142416321 : n ≤ 20142416321 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00289 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00290 n (by omega) (by omega)
        else
          if h_20231709929 : n ≤ 20231709929 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00291 n (by omega) (by omega)
          else
            if h_20276511737 : n ≤ 20276511737 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00292 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00293 n (by omega) (by omega)
      else
        if h_20456757823 : n ≤ 20456757823 then
          if h_20366426453 : n ≤ 20366426453 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00294 n (by omega) (by omega)
          else
            if h_20411539933 : n ≤ 20411539933 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00295 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00296 n (by omega) (by omega)
        else
          if h_20547507821 : n ≤ 20547507821 then
            if h_20502080369 : n ≤ 20502080369 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00297 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00298 n (by omega) (by omega)
          else
            if h_20593040387 : n ≤ 20593040387 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00299 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00300 n (by omega) (by omega)
