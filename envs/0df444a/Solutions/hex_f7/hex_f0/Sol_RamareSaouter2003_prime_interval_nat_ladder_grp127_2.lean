-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp127
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:15:33.523967+00:00
-- url     : https://prove2.me/submissions/fa451ead-ddf9-4782-8a98-f42c0f0e5594

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_10.hex_08.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06301
import Theorems.hex_d3.hex_76.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06302
import Theorems.hex_c0.hex_01.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06303
import Theorems.hex_93.hex_1e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06304
import Theorems.hex_96.hex_1f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06305
import Theorems.hex_16.hex_dc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06306
import Theorems.hex_19.hex_55.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06307
import Theorems.hex_18.hex_c2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06308
import Theorems.hex_b9.hex_c2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06309
import Theorems.hex_a3.hex_b4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06310
import Theorems.hex_90.hex_33.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06311
import Theorems.hex_bb.hex_21.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06312
import Theorems.hex_0b.hex_45.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06313
import Theorems.hex_22.hex_36.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06314
import Theorems.hex_ca.hex_54.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06315
import Theorems.hex_ce.hex_3c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06316
import Theorems.hex_34.hex_4c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06317
import Theorems.hex_83.hex_10.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06318
import Theorems.hex_73.hex_b4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06319
import Theorems.hex_84.hex_fb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06320
import Theorems.hex_55.hex_7b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06321
import Theorems.hex_31.hex_48.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06322
import Theorems.hex_34.hex_43.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06323
import Theorems.hex_39.hex_59.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06324
import Theorems.hex_6d.hex_f3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06325
import Theorems.hex_f4.hex_fd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06326
import Theorems.hex_c8.hex_e8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06327
import Theorems.hex_a9.hex_f0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06328
import Theorems.hex_1c.hex_60.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06329
import Theorems.hex_c8.hex_94.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06330
import Theorems.hex_0c.hex_6f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06331
import Theorems.hex_6a.hex_a9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06332
import Theorems.hex_51.hex_af.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06333
import Theorems.hex_11.hex_56.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06334
import Theorems.hex_f2.hex_ca.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06335
import Theorems.hex_ef.hex_31.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06336
import Theorems.hex_d7.hex_63.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06337
import Theorems.hex_12.hex_c8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06338
import Theorems.hex_f4.hex_a7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06339
import Theorems.hex_d3.hex_d3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06340
import Theorems.hex_98.hex_89.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06341
import Theorems.hex_e3.hex_53.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06342
import Theorems.hex_78.hex_ee.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06343
import Theorems.hex_fb.hex_4c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06344
import Theorems.hex_81.hex_db.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06345
import Theorems.hex_95.hex_e3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06346
import Theorems.hex_ff.hex_84.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06347
import Theorems.hex_c2.hex_1e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06348
import Theorems.hex_e3.hex_4b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06349
import Theorems.hex_2a.hex_63.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06350

theorem solution (n : Nat)
    (hn : 122786617740997081 < n) (hupper : n <= 141430315807842023) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_131779110575926831 : n ≤ 131779110575926831 then
    if h_127023665747056619 : n ≤ 127023665747056619 then
      if h_124887154801451683 : n ≤ 124887154801451683 then
        if h_123832444894946653 : n ≤ 123832444894946653 then
          if h_123134209264292777 : n ≤ 123134209264292777 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06301 n (by omega) (by omega)
          else
            if h_123482828387110799 : n ≤ 123482828387110799 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06302 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06303 n (by omega) (by omega)
        else
          if h_124182985529249117 : n ≤ 124182985529249117 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06304 n (by omega) (by omega)
          else
            if h_124534579945098887 : n ≤ 124534579945098887 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06305 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06306 n (by omega) (by omega)
      else
        if h_125950886997100229 : n ≤ 125950886997100229 then
          if h_125240745408294343 : n ≤ 125240745408294343 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06307 n (by omega) (by omega)
          else
            if h_125595339168226061 : n ≤ 125595339168226061 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06308 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06309 n (by omega) (by omega)
        else
          if h_126307474752100303 : n ≤ 126307474752100303 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06310 n (by omega) (by omega)
          else
            if h_126665078364258971 : n ≤ 126665078364258971 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06311 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06312 n (by omega) (by omega)
    else
      if h_129196778303581873 : n ≤ 129196778303581873 then
        if h_128105621713836731 : n ≤ 128105621713836731 then
          if h_127383288261440339 : n ≤ 127383288261440339 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06313 n (by omega) (by omega)
          else
            if h_127743945941186011 : n ≤ 127743945941186011 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06314 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06315 n (by omega) (by omega)
        else
          if h_128468312688492449 : n ≤ 128468312688492449 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06316 n (by omega) (by omega)
          else
            if h_128832030341889011 : n ≤ 128832030341889011 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06317 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06318 n (by omega) (by omega)
      else
        if h_130297234564195157 : n ≤ 130297234564195157 then
          if h_129562569561190939 : n ≤ 129562569561190939 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06319 n (by omega) (by omega)
          else
            if h_129929396980213991 : n ≤ 129929396980213991 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06320 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06321 n (by omega) (by omega)
        else
          if h_131036061662494699 : n ≤ 131036061662494699 then
            if h_130666128529513373 : n ≤ 130666128529513373 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06322 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06323 n (by omega) (by omega)
          else
            if h_131407058538922609 : n ≤ 131407058538922609 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06324 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06325 n (by omega) (by omega)
  else
    if h_136326579555081781 : n ≤ 136326579555081781 then
      if h_134033555476734919 : n ≤ 134033555476734919 then
        if h_132901578741345793 : n ≤ 132901578741345793 then
          if h_132152211316859681 : n ≤ 132152211316859681 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06326 n (by omega) (by omega)
          else
            if h_132526358630435389 : n ≤ 132526358630435389 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06327 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06328 n (by omega) (by omega)
        else
          if h_133277827946378749 : n ≤ 133277827946378749 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06329 n (by omega) (by omega)
          else
            if h_133655144965059661 : n ≤ 133655144965059661 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06330 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06331 n (by omega) (by omega)
      else
        if h_135175228264953281 : n ≤ 135175228264953281 then
          if h_134413042011721427 : n ≤ 134413042011721427 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06332 n (by omega) (by omega)
          else
            if h_134793593736305941 : n ≤ 134793593736305941 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06333 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06334 n (by omega) (by omega)
        else
          if h_135557921419678811 : n ≤ 135557921419678811 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06335 n (by omega) (by omega)
          else
            if h_135941701933728991 : n ≤ 135941701933728991 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06336 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06337 n (by omega) (by omega)
    else
      if h_138658791999341567 : n ≤ 138658791999341567 then
        if h_137487735963384421 : n ≤ 137487735963384421 then
          if h_136712552146085633 : n ≤ 136712552146085633 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06338 n (by omega) (by omega)
          else
            if h_137099588689378027 : n ≤ 137099588689378027 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06339 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06340 n (by omega) (by omega)
        else
          if h_137876985165543289 : n ≤ 137876985165543289 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06341 n (by omega) (by omega)
          else
            if h_138267357253018739 : n ≤ 138267357253018739 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06342 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06343 n (by omega) (by omega)
      else
        if h_139839882751950203 : n ≤ 139839882751950203 then
          if h_139051376788455349 : n ≤ 139051376788455349 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06344 n (by omega) (by omega)
          else
            if h_139445071414394519 : n ≤ 139445071414394519 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06345 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06346 n (by omega) (by omega)
        else
          if h_140632846331991017 : n ≤ 140632846331991017 then
            if h_140235811700376781 : n ≤ 140235811700376781 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06347 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06348 n (by omega) (by omega)
          else
            if h_141031015339637321 : n ≤ 141031015339637321 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06349 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06350 n (by omega) (by omega)
