-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp149
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:15:19.369642+00:00
-- url     : https://prove2.me/submissions/3e007b79-3676-4737-a994-fe23c6811522

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_fa.hex_f7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07395
import Theorems.hex_ce.hex_98.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07396
import Theorems.hex_0b.hex_a6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07397
import Theorems.hex_00.hex_44.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07398
import Theorems.hex_b7.hex_1f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07399
import Theorems.hex_de.hex_52.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07400
import Theorems.hex_de.hex_35.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07401
import Theorems.hex_92.hex_5b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07402
import Theorems.hex_da.hex_d2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07403
import Theorems.hex_cd.hex_10.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07404
import Theorems.hex_15.hex_cb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07405
import Theorems.hex_73.hex_21.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07406
import Theorems.hex_75.hex_2c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07407
import Theorems.hex_d2.hex_33.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07408
import Theorems.hex_47.hex_f1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07409
import Theorems.hex_9c.hex_81.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07410
import Theorems.hex_fa.hex_ad.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07411
import Theorems.hex_16.hex_a0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07412
import Theorems.hex_0c.hex_99.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07413
import Theorems.hex_42.hex_9f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07414
import Theorems.hex_c7.hex_08.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07415
import Theorems.hex_65.hex_ae.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07416
import Theorems.hex_f7.hex_ea.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07417
import Theorems.hex_9a.hex_21.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07418
import Theorems.hex_ff.hex_25.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07419
import Theorems.hex_a6.hex_c8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07420
import Theorems.hex_4a.hex_12.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07421
import Theorems.hex_ea.hex_64.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07422
import Theorems.hex_48.hex_a8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07423
import Theorems.hex_eb.hex_fb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07424
import Theorems.hex_c7.hex_fa.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07425
import Theorems.hex_5b.hex_ff.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07426
import Theorems.hex_a2.hex_17.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07427
import Theorems.hex_a5.hex_2e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07428
import Theorems.hex_ab.hex_70.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07429
import Theorems.hex_5a.hex_ee.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07430
import Theorems.hex_cd.hex_e8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07431
import Theorems.hex_c5.hex_df.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07432
import Theorems.hex_ad.hex_85.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07433
import Theorems.hex_a3.hex_6a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07434
import Theorems.hex_5a.hex_5f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07435
import Theorems.hex_9b.hex_6a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07436
import Theorems.hex_06.hex_53.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07437
import Theorems.hex_99.hex_f3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07438
import Theorems.hex_06.hex_a2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07439
import Theorems.hex_f0.hex_2e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07440
import Theorems.hex_a0.hex_fe.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07441
import Theorems.hex_12.hex_38.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07442
import Theorems.hex_c4.hex_40.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07443

theorem solution (n : Nat)
    (hn : 2706634033163334233 < n) (hupper : n <= 3108818837989423529) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_2896666323243109367 : n ≤ 2896666323243109367 then
    if h_2800038518111129311 : n ≤ 2800038518111129311 then
      if h_2752940124603708433 : n ≤ 2752940124603708433 then
        if h_2729688886108246991 : n ≤ 2729688886108246991 then
          if h_2714297341305680693 : n ≤ 2714297341305680693 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07395 n (by omega) (by omega)
          else
            if h_2721982170212032661 : n ≤ 2721982170212032661 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07396 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07397 n (by omega) (by omega)
        else
          if h_2737417376567205391 : n ≤ 2737417376567205391 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07398 n (by omega) (by omega)
          else
            if h_2745167793785881823 : n ≤ 2745167793785881823 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07399 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07400 n (by omega) (by omega)
      else
        if h_2776389440363833207 : n ≤ 2776389440363833207 then
          if h_2760734472067239821 : n ≤ 2760734472067239821 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07401 n (by omega) (by omega)
          else
            if h_2768550932780229437 : n ≤ 2768550932780229437 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07402 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07403 n (by omega) (by omega)
        else
          if h_2784250225134880109 : n ≤ 2784250225134880109 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07404 n (by omega) (by omega)
          else
            if h_2792133267761319277 : n ≤ 2792133267761319277 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07405 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07406 n (by omega) (by omega)
    else
      if h_2847942479940769667 : n ≤ 2847942479940769667 then
        if h_2823889122037303577 : n ≤ 2823889122037303577 then
          if h_2807966251281773719 : n ≤ 2807966251281773719 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07407 n (by omega) (by omega)
          else
            if h_2815916451245376257 : n ≤ 2815916451245376257 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07408 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07409 n (by omega) (by omega)
        else
          if h_2831884341429528173 : n ≤ 2831884341429528173 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07410 n (by omega) (by omega)
          else
            if h_2839901924870547613 : n ≤ 2839901924870547613 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07411 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07412 n (by omega) (by omega)
      else
        if h_2872201119084651577 : n ≤ 2872201119084651577 then
          if h_2856005842252770343 : n ≤ 2856005842252770343 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07413 n (by omega) (by omega)
          else
            if h_2864092043674648529 : n ≤ 2864092043674648529 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07414 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07415 n (by omega) (by omega)
        else
          if h_2880333191648730563 : n ≤ 2880333191648730563 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07416 n (by omega) (by omega)
          else
            if h_2888488167541803847 : n ≤ 2888488167541803847 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07417 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07418 n (by omega) (by omega)
  else
    if h_2996629048991725729 : n ≤ 2996629048991725729 then
      if h_2946223809378193291 : n ≤ 2946223809378193291 then
        if h_2921339949033833339 : n ≤ 2921339949033833339 then
          if h_2904867581880912623 : n ≤ 2904867581880912623 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07419 n (by omega) (by omega)
          else
            if h_2913092115369593041 : n ≤ 2913092115369593041 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07420 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07421 n (by omega) (by omega)
        else
          if h_2929611112165747133 : n ≤ 2929611112165747133 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07422 n (by omega) (by omega)
          else
            if h_2937905743067099087 : n ≤ 2937905743067099087 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07423 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07424 n (by omega) (by omega)
      else
        if h_2971319503450983637 : n ≤ 2971319503450983637 then
          if h_2954565412330053307 : n ≤ 2954565412330053307 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07425 n (by omega) (by omega)
          else
            if h_2962930601691924323 : n ≤ 2962930601691924323 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07426 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07427 n (by omega) (by omega)
        else
          if h_2979732105633888919 : n ≤ 2979732105633888919 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07428 n (by omega) (by omega)
          else
            if h_2988168624687091711 : n ≤ 2988168624687091711 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07429 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07430 n (by omega) (by omega)
    else
      if h_3047896911951497423 : n ≤ 3047896911951497423 then
        if h_3022154268822828437 : n ≤ 3022154268822828437 then
          if h_3005113412050048549 : n ≤ 3005113412050048549 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07431 n (by omega) (by omega)
          else
            if h_3013621799183563639 : n ≤ 3013621799183563639 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07432 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07433 n (by omega) (by omega)
        else
          if h_3030710888912114623 : n ≤ 3030710888912114623 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07434 n (by omega) (by omega)
          else
            if h_3039291759844546163 : n ≤ 3039291759844546163 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07435 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07436 n (by omega) (by omega)
      else
        if h_3073858816910052817 : n ≤ 3073858816910052817 then
          if h_3056526442310759849 : n ≤ 3056526442310759849 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07437 n (by omega) (by omega)
          else
            if h_3065180385219156229 : n ≤ 3065180385219156229 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07438 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07439 n (by omega) (by omega)
        else
          if h_3091289308628252729 : n ≤ 3091289308628252729 then
            if h_3082561673370477211 : n ≤ 3082561673370477211 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07440 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07441 n (by omega) (by omega)
          else
            if h_3100041669999851509 : n ≤ 3100041669999851509 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07442 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07443 n (by omega) (by omega)
