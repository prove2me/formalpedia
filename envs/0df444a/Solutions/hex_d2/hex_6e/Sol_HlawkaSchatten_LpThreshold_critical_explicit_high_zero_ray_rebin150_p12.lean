-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p12
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:32:46.752225+00:00
-- url     : https://prove2.me/submissions/556c81d1-7ca3-41f9-b13d-e5faf6a1a745

import Theorems.hex_93.hex_e6.Thm_HlawkaLower_criticalCornerPowers
import Definitions.hex_3c.hex_b1.Def_HlawkaLowerCornerProjections

open scoped BigOperators NNReal Topology
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 45000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaExplicitHighZeroBox10100101Ray0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(607/7920:ℚ), (7063/15840:ℚ), (2521/5280:ℚ), (0:ℚ)],![(2521/5280:ℚ), (7063/15840:ℚ), (607/7920:ℚ)]⟩,
  ⟨![(607/8000:ℚ), (7063/16000:ℚ), (7563/16000:ℚ), (1/100:ℚ)],![(980836051/2097152000:ℚ), (3746779099/8388608000:ℚ), (718484697/8388608000:ℚ)]⟩,
  ⟨![(397/5280:ℚ), (1181/2640:ℚ), (2521/5280:ℚ), (0:ℚ)],![(2521/5280:ℚ), (1181/2640:ℚ), (397/5280:ℚ)]⟩,
  ⟨![(1191/16000:ℚ), (3543/8000:ℚ), (7563/16000:ℚ), (1/100:ℚ)],![(3923300739/8388608000:ℚ), (3758875833/8388608000:ℚ), (176607857/2097152000:ℚ)]⟩,
  ⟨![(607/7920:ℚ), (289/660:ℚ), (769/1584:ℚ), (0:ℚ)],![(769/1584:ℚ), (289/660:ℚ), (607/7920:ℚ)]⟩,
  ⟨![(607/8000:ℚ), (867/2000:ℚ), (769/1600:ℚ), (1/100:ℚ)],![(15946669/33554432:ℚ), (460418741/1048576000:ℚ), (359295411/4194304000:ℚ)]⟩,
  ⟨![(2/33:ℚ), (1181/2640:ℚ), (433/880:ℚ), (0:ℚ)],![(433/880:ℚ), (1181/2640:ℚ), (2/33:ℚ)]⟩,
  ⟨![(3/50:ℚ), (3543/8000:ℚ), (3897/8000:ℚ), (1/100:ℚ)],![(4043582207/8388608000:ℚ), (3759604123/8388608000:ℚ), (58542167/838860800:ℚ)]⟩,
  ⟨![(133/1980:ℚ), (289/660:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (289/660:ℚ), (133/1980:ℚ)]⟩,
  ⟨![(133/2000:ℚ), (867/2000:ℚ), (49/100:ℚ), (1/100:ℚ)],![(16233509/33554432:ℚ), (3690283133/8388608000:ℚ), (639947617/8388608000:ℚ)]⟩,
  ⟨![(2/33:ℚ), (4/9:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (4/9:ℚ), (2/33:ℚ)]⟩,
  ⟨![(3/50:ℚ), (11/25:ℚ), (49/100:ℚ), (1/100:ℚ)],![(32541689/67108864:ℚ), (747095041/1677721600:ℚ), (58542167/838860800:ℚ)]⟩
]

private def profiles : List CornerProfile := rayProfiles.map (fun p => cornerProfileOf 0 p.weights p.coefficients)

private theorem hp : profiles.Forall (fun p => p.Nonneg) := by decide +kernel

private theorem qloPos : 0 < qLo := by norm_num [qLo]

private theorem qhiTwo : qHi < 2 := by norm_num [qHi]

private theorem qBounds : (qLo:ℝ) ≤ criticalQ ∧ criticalQ ≤ (qHi:ℝ) :=
  criticalQ_tight_rational_bounds

private theorem qOne : 1 < criticalQ :=
  (show (1:ℝ) < (qLo:ℝ) by norm_num [qLo]).trans_le qBounds.1

private theorem qTwo : criticalQ ≤ 2 :=
  qBounds.2.trans (by norm_num [qHi])

private theorem qloOne : 1 ≤ qLo := by norm_num [qLo]

private theorem qloStrict : 1 < qLo := by norm_num [qLo]

private theorem hOmitted : rayProfiles.Forall RayProfile.OmittedCoherent := by decide +kernel

private def box_root : RayRectangle := RayRectangle.root

private def box_0 : RayRectangle := box_root.half false false

private def box_00 : RayRectangle := box_0.half false false

private def box_000 : RayRectangle := box_00.half true false

private def box_0000 : RayRectangle := box_000.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.1)

private def pw1 := cornerPower qLo qHi (13778363/16777216:ℚ) (7318977353746,7318977353764) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (19776069/16777216:ℚ) (12977712149594,12977712149619) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw1,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (HlawkaLower.criticalCornerPowers.1.1)

private def pw4 := cornerPower qLo qHi (385163/1048576:ℚ) (2044617514550,2044617514574) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (1187701/1048576:ℚ) (12183102471313,12183102471332) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (909451/1048576:ℚ) (7980252884433,7980252884448) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (20134121/33554432:ℚ) (4450696996396,4450696996423) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (30197527/33554432:ℚ) (8461410654180,8461410654193) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (36911337/33554432:ℚ) (11631430088480,11631430088495) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw8,pw7,pw9]⟩

private def pw10 := cornerPower qLo qHi (646899/4194304:ℚ) (516761695466,516761695479) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (3547405/4194304:ℚ) (7668233975587,7668233975604) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (2744051/4194304:ℚ) (5104374900154,5104374900180) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw12,pw12]⟩

private def pw13 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (HlawkaLower.criticalCornerPowers.1.2.2.2.1)

private def pw14 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.1)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw16 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.1)

private def pw17 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw18 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.1)

private def shift_0000 : Fin 3 → ℚ := ![(29009/4194304:ℚ), (1511165/8388608:ℚ), (-1574435/2097152:ℚ)]

private def mixed_0000 : ℚ := (272581/4194304:ℚ)

private def form_0000 : CornerBilinear := cornerBilinearOf 0 shift_0000 mixed_0000

private theorem check_0000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000) (cross:=mixed_0000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000) (ps:=profiles) box_0000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw16,pw17,pw18] (by decide +kernel) (gx:=gap0Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_0001 : RayRectangle := box_000.half true true

private def box_00010 : RayRectangle := box_0001.half false false

private def box_000100 : RayRectangle := box_00010.half true false

private def pw19 := cornerPower qLo qHi (1248967/8388608:ℚ) (488670140173,488670140186) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (9236793/8388608:ℚ) (11649332973542,11649332973557) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (7540423/8388608:ℚ) (8445501503043,8445501503055) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw19,pw20,pw21,pw19]⟩

private def pw22 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw23 := cornerPower qLo qHi (8575505/33554432:ℚ) (1150602388906,1150602388926) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (33367535/33554432:ℚ) (9911862080946,9911862080950) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (25352721/33554432:ℚ) (6413128488844,6413128488866) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (16964113/33554432:ℚ) (3392379367417,3392379367445) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw22,pw3,![pw23,pw24,pw25,pw26]⟩

private def pw27 := cornerPower qLo qHi (386055/8388608:ℚ) (76004726221,76004726226) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (8002553/8388608:ℚ) (9280460819051,9280460819059) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (6677511/8388608:ℚ) (6965774057359,6965774057379) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (2483207/8388608:ℚ) (1452335045943,1452335045965) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw22,pw13,![pw27,pw28,pw29,pw30]⟩

private def pw31 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.1)

private def pw32 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap1Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw32.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw33 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap2Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw33.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw33 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw34 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw35 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw36 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw37 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_000100 : Fin 3 → ℚ := ![(457349/4194304:ℚ), (1040719/4194304:ℚ), (-242849/524288:ℚ)]

private def mixed_000100 : ℚ := (298063/1048576:ℚ)

private def form_000100 : CornerBilinear := cornerBilinearOf 0 shift_000100 mixed_000100

private theorem check_000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100) (cross:=mixed_000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100) (ps:=profiles) box_000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw35,pw36,pw37] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_000101 : RayRectangle := box_00010.half true true

private def pw38 := cornerPower qLo qHi (0:ℚ) (0,0) (HlawkaLower.criticalCornerPowers.1.2.2.1)

private def pw39 := cornerPower qLo qHi (300529/8388608:ℚ) (51104088538,51104088542) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (8689137/8388608:ℚ) (10573747047589,10573747047596) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (8088079/8388608:ℚ) (9438153509136,9438153509143) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw0,pw38,![pw39,pw40,pw41,pw39]⟩

private def pw42 := cornerPower qLo qHi (4611821/33554432:ℚ) (430483552530,430483552542) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (29777645/33554432:ℚ) (8275696749701,8275696749714) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (28942611/33554432:ℚ) (7910903670193,7910903670208) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (3776787/33554432:ℚ) (313661449680,313661449690) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw22,pw38,![pw42,pw43,pw44,pw45]⟩

private def gap3Cap : ℚ := 4*(pw31.cert.values.hi)

private theorem gap3 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_uniform pw31 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw46 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (HlawkaLower.criticalCornerPowers.2.2.1.2.1)

private def pw47 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.1)

private def pw48 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (HlawkaLower.criticalCornerPowers.2.1.2.2.1)

private def shift_000101 : Fin 3 → ℚ := ![(242035/2097152:ℚ), (784599/4194304:ℚ), (-458977/1048576:ℚ)]

private def mixed_000101 : ℚ := (41943/1048576:ℚ)

private def form_000101 : CornerBilinear := cornerBilinearOf 0 shift_000101 mixed_000101

private theorem check_000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000101) (cross:=mixed_000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000101) (ps:=profiles) box_000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt7 pt6 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw46,pw18,pw47,pw48] (by decide +kernel) (gx:=gap1Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private theorem check_00010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00010 :=
  adaptiveCornerCheck_split box_00010 true check_000100 check_000101

private def box_00011 : RayRectangle := box_0001.half false true

private def pw49 := cornerPower qLo qHi (2055377/8388608:ℚ) (1076235784271,1076235784290) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (6249681/8388608:ℚ) (6271782580353,6271782580375) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (6333231/8388608:ℚ) (6405193167305,6405193167327) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (2138927/8388608:ℚ) (1146395214562,1146395214581) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw3,pw38,![pw49,pw50,pw51,pw52]⟩

private def gap4Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap5Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap5 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw53 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw54 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.1)

private def pw55 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (HlawkaLower.criticalCornerPowers.2.2.1.1)

private def shift_00011 : Fin 3 → ℚ := ![(668167/8388608:ℚ), (584617/4194304:ℚ), (-678355/1048576:ℚ)]

private def mixed_00011 : ℚ := (-104687/1048576:ℚ)

private def form_00011 : CornerBilinear := cornerBilinearOf 0 shift_00011 mixed_00011

private theorem check_00011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011) (cross:=mixed_00011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011) (ps:=profiles) box_00011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt8 pt3 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw53,pw54,pw17,pw55] (by decide +kernel) (gx:=gap4Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private theorem check_0001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001 :=
  adaptiveCornerCheck_split box_0001 false check_00010 check_00011

private theorem check_000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_split box_000 true check_0000 check_0001

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half true false

private def box_00100 : RayRectangle := box_0010.half false false

private def box_001000 : RayRectangle := box_00100.half true false

private def box_0010000 : RayRectangle := box_001000.half true false

private def box_00100000 : RayRectangle := box_0010000.half false false

private def box_001000000 : RayRectangle := box_00100000.half true false

private def pw56 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.1)

private def pw57 := cornerPower qLo qHi (1430113/16777216:ℚ) (201892914097,201892914105) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (17158753/16777216:ℚ) (10362832275890,10362832275896) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (16395679/16777216:ℚ) (9641962756448,9641962756453) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw0,pw56,![pw57,pw58,pw59,pw57]⟩

private def pw60 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.1)

private def pw61 := cornerPower qLo qHi (1432063/16777216:ℚ) (202329407272,202329407280) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (16112127/16777216:ℚ) (9379008573587,9379008573594) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (15345153/16777216:ℚ) (8681300838810,8681300838822) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (665089/16777216:ℚ) (59997887663,59997887668) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw60,pw38,![pw61,pw62,pw63,pw64]⟩

private def pw65 := cornerPower qLo qHi (2251781/16777216:ℚ) (414577396470,414577396482) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (15883269/16777216:ℚ) (9168738452642,9168738452651) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (15574011/16777216:ℚ) (8887404215048,8887404215058) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (154629/16777216:ℚ) (5941846708,5941846711) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw60,pw56,![pw65,pw66,pw67,pw68]⟩

private def gap6Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-7/8:ℚ) pw17.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw69 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.1)

private def gap7Cap : ℚ := 4*(pw69.cert.values.hi)

private theorem gap7 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_uniform pw69 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw70 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.1)

private def pw71 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (HlawkaLower.criticalCornerPowers.2.1.2.1)

private def shift_001000000 : Fin 3 → ℚ := ![(569755/4194304:ℚ), (217571/1048576:ℚ), (-230071/524288:ℚ)]

private def mixed_001000000 : ℚ := (9337/65536:ℚ)

private def form_001000000 : CornerBilinear := cornerBilinearOf 0 shift_001000000 mixed_001000000

private theorem check_001000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000000) (cross:=mixed_001000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000000) (ps:=profiles) box_001000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt10 pt11 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw46,pw70,pw54,pw71] (by decide +kernel) (gx:=gap6Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_001000001 : RayRectangle := box_00100000.half true true

private def pw72 := cornerPower qLo qHi (2301505/16777216:ℚ) (429180729279,429180729291) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (16981569/16777216:ℚ) (10193741191559,10193741191563) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (16572863/16777216:ℚ) (9807634345875,9807634345879) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw0,pw31,![pw72,pw73,pw74,pw72]⟩

private def pw75 := cornerPower qLo qHi (3114365/16777216:ℚ) (693165698597,693165698612) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (15697277/16777216:ℚ) (8999152241497,8999152241506) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (15760003/16777216:ℚ) (9056214750997,9056214751006) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (1017213/16777216:ℚ) (117655566024,117655566031) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw60,pw31,![pw75,pw76,pw77,pw78]⟩

private def pw79 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.1)

private def gap8Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw79.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw79 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw80 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (HlawkaLower.criticalCornerPowers.2.1.1)

private def pw81 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.1)

private def shift_001000001 : Fin 3 → ℚ := ![(1186079/8388608:ℚ), (54525/262144:ℚ), (-8645/16384:ℚ)]

private def mixed_001000001 : ℚ := (1101/8192:ℚ)

private def form_001000001 : CornerBilinear := cornerBilinearOf 0 shift_001000001 mixed_001000001

private theorem check_001000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000001) (cross:=mixed_001000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000001) (ps:=profiles) box_001000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt13 pt12 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw81,pw54,pw46] (by decide +kernel) (gx:=gap6Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_00100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000 :=
  adaptiveCornerCheck_split box_00100000 true check_001000000 check_001000001

private def box_00100001 : RayRectangle := box_0010000.half false true

private def pw82 := cornerPower qLo qHi (8131605/33554432:ℚ) (1057642514579,1057642514598) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (29103125/33554432:ℚ) (7980554075871,7980554075886) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (29617131/33554432:ℚ) (8205103956032,8205103956046) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (257003/33554432:ℚ) (4431163745,4431163748) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw22,pw31,![pw82,pw83,pw84,pw85]⟩

private def gap9Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw32.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap10Cap : ℚ := 4*(pw56.cert.values.hi)

private theorem gap10 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_uniform pw56 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw86 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_00100001 : Fin 3 → ℚ := ![(1679225/16777216:ℚ), (349457/2097152:ℚ), (-147107/131072:ℚ)]

private def mixed_00100001 : ℚ := (-38795/65536:ℚ)

private def form_00100001 : CornerBilinear := cornerBilinearOf 0 shift_00100001 mixed_00100001

private theorem check_00100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100001) (cross:=mixed_00100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100001) (ps:=profiles) box_00100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt14 pt8 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw33,pw47,pw47,pw86] (by decide +kernel) (gx:=gap9Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_0010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000 :=
  adaptiveCornerCheck_split box_0010000 false check_00100000 check_00100001

private def box_0010001 : RayRectangle := box_001000.half true true

private def box_00100010 : RayRectangle := box_0010001.half false false

private def box_001000100 : RayRectangle := box_00100010.half false false

private def box_0010001000 : RayRectangle := box_001000100.half true false

private def pw87 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw88 := cornerPower qLo qHi (3195675/16777216:ℚ) (722067336235,722067336250) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (16827163/16777216:ℚ) (10047226563022,10047226563026) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (16727269/16777216:ℚ) (9952855609423,9952855609427) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw0,pw87,![pw88,pw89,pw90,pw88]⟩

private def pw91 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw92 := cornerPower qLo qHi (5326719/33554432:ℚ) (540947548718,540947548732) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (32589695/33554432:ℚ) (9548148527186,9548148527192) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (32422017/33554432:ℚ) (9470402279268,9470402279275) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (3229567/33554432:ℚ) (244747496045,244747496054) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw91,pw31,![pw92,pw93,pw94,pw95]⟩

private def pw96 := cornerPower qLo qHi (7092265/33554432:ℚ) (851541631692,851541631709) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (32258089/33554432:ℚ) (9394621796691,9394621796698) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (32753623/33554432:ℚ) (9624382582338,9624382582343) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (4995113/33554432:ℚ) (488553095516,488553095529) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw91,pw87,![pw96,pw97,pw98,pw99]⟩

private def pw100 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.1)

private def gap11Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-15/16:ℚ) pw100.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw100 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap12Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (3/16:ℚ) pw86.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw86 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw101 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0010001000 : Fin 3 → ℚ := ![(1721067/8388608:ℚ), (279279/1048576:ℚ), (-93765/262144:ℚ)]

private def mixed_0010001000 : ℚ := (11397/32768:ℚ)

private def form_0010001000 : CornerBilinear := cornerBilinearOf 0 shift_0010001000 mixed_0010001000

private theorem check_0010001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010001000) (cross:=mixed_0010001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010001000) (ps:=profiles) box_0010001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt16 pt17 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw81,pw54,pw101] (by decide +kernel) (gx:=gap11Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_0010001001 : RayRectangle := box_001000100.half true true

private def box_00100010010 : RayRectangle := box_0010001001.half false false

private theorem check_00100010010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100010010 :=
  adaptiveCornerCheck_omitted (r:=box_00100010010) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(899171284973,899171284991),
    (3756064194031,3756064194101),
    (4444444444440,4444444444509)⟩,⟨(799522910413,799522910430),
    (3376097236044,3376097236114),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00100010011 : RayRectangle := box_0010001001.half false true

private def pw102 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (1707161/8388608:ℚ) (801922663887,801922663904) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (8260761/8388608:ℚ) (9759522038072,9759522038077) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (8254311/8388608:ℚ) (9747447014247,9747447014252) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (1445017/8388608:ℚ) (615713656829,615713656843) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw102,pw87,![pw103,pw104,pw105,pw106]⟩

private def pw107 := cornerPower qLo qHi (8654365/33554432:ℚ) (1167417757214,1167417757234) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (32771613/33554432:ℚ) (9632762378299,9632762378305) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (33288675/33554432:ℚ) (9874759298069,9874759298073) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (7605789/33554432:ℚ) (951314829613,951314829631) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw102,pw13,![pw107,pw108,pw109,pw110]⟩

private def pw111 := cornerPower qLo qHi (4460565/16777216:ℚ) (1224964455552,1224964455572) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (15994901/16777216:ℚ) (9271083860817,9271083860824) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (16510955/16777216:ℚ) (9749630406374,9749630406379) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (3411989/16777216:ℚ) (801054353632,801054353649) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw91,pw13,![pw111,pw112,pw113,pw114]⟩

private def pw115 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.1)

private def gap13Cap : ℚ := cornerBlendUpper qHi (-31/32:ℚ) (-15/16:ℚ) pw100.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((-31/32:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw100 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap14Cap : ℚ := cornerBlendUpper qHi (3/16:ℚ) (1/4:ℚ) pw80.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((3/16:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw80 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00100010011 : Fin 3 → ℚ := ![(1886469/4194304:ℚ), (270099/524288:ℚ), (-874609/1048576:ℚ)]

private def mixed_00100010011 : ℚ := (-393/4096:ℚ)

private def form_00100010011 : CornerBilinear := cornerBilinearOf 0 shift_00100010011 mixed_00100010011

private theorem check_00100010011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100010011) (cross:=mixed_00100010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100010011) (ps:=profiles) box_00100010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt20 pt18 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw53,pw54,pw54,pw33] (by decide +kernel) (gx:=gap13Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_0010001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001001 :=
  adaptiveCornerCheck_split box_0010001001 false check_00100010010 check_00100010011

private theorem check_001000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000100 :=
  adaptiveCornerCheck_split box_001000100 true check_0010001000 check_0010001001

private def box_001000101 : RayRectangle := box_00100010.half false true

private def pw116 := cornerPower qLo qHi (9810823/33554432:ℚ) (1424162582969,1424162582991) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (30782343/33554432:ℚ) (8722600419024,8722600419035) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (32132217/33554432:ℚ) (9336586448944,9336586448952) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (5616519/33554432:ℚ) (588330136528,588330136542) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw60,pw13,![pw116,pw117,pw118,pw119]⟩

private def gap15Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-7/8:ℚ) pw17.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap16Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw86.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw86 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001000101 : Fin 3 → ℚ := ![(1329973/16777216:ℚ), (134247/1048576:ℚ), (-1312489/2097152:ℚ)]

private def mixed_001000101 : ℚ := (6159/65536:ℚ)

private def form_001000101 : CornerBilinear := cornerBilinearOf 0 shift_001000101 mixed_001000101

private theorem check_001000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000101) (cross:=mixed_001000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000101) (ps:=profiles) box_001000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt21 pt14 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw48,pw54,pw54,pw101] (by decide +kernel) (gx:=gap15Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_00100010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100010 :=
  adaptiveCornerCheck_split box_00100010 false check_001000100 check_001000101

private def box_00100011 : RayRectangle := box_0010001.half false true

private def pw120 := cornerPower qLo qHi (11684189/33554432:ℚ) (1878656333441,1878656333465) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (28461405/33554432:ℚ) (7703452236512,7703452236528) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (30258851/33554432:ℚ) (8488661417124,8488661417137) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (3295581/33554432:ℚ) (252723960549,252723960558) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw22,pw13,![pw120,pw121,pw122,pw123]⟩

private def shift_00100011 : Fin 3 → ℚ := ![(603891/16777216:ℚ), (5149/65536:ℚ), (-639189/1048576:ℚ)]

private def mixed_00100011 : ℚ := (29509/262144:ℚ)

private def form_00100011 : CornerBilinear := cornerBilinearOf 0 shift_00100011 mixed_00100011

private theorem check_00100011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100011) (cross:=mixed_00100011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100011) (ps:=profiles) box_00100011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt22 pt15 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw100,pw47,pw80] (by decide +kernel) (gx:=gap9Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_0010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001 :=
  adaptiveCornerCheck_split box_0010001 false check_00100010 check_00100011

private theorem check_001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000 :=
  adaptiveCornerCheck_split box_001000 true check_0010000 check_0010001

private def box_001001 : RayRectangle := box_00100.half true true

private def box_0010010 : RayRectangle := box_001001.half false false

private def box_00100100 : RayRectangle := box_0010010.half false false

private def box_001001000 : RayRectangle := box_00100100.half true false

private def box_0010010000 : RayRectangle := box_001001000.half false false

private def box_00100100000 : RayRectangle := box_0010010000.half true false

private theorem check_00100100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100100000 :=
  adaptiveCornerCheck_omitted (r:=box_00100100000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(1339159542896,1339159542917),
    (4444444444440,4444444444509),
    (5064145854069,5064145854135)⟩,⟨(1223172958066,1223172958086),
    (4110497302741,4110497302810),
    (5064145854069,5064145854135)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00100100001 : RayRectangle := box_0010010000.half true true

private theorem check_00100100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100100001 :=
  adaptiveCornerCheck_omitted (r:=box_00100100001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(1840611287094,1840611287117),
    (5064145854069,5064145854135),
    (5634096291049,5634096291111)⟩,⟨(1709780940572,1709780940595),
    (4761456152524,4761456152591),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010010000 :=
  adaptiveCornerCheck_split box_0010010000 true check_00100100000 check_00100100001

private def box_0010010001 : RayRectangle := box_001001000.half false true

private def box_00100100010 : RayRectangle := box_0010010001.half true false

private def box_001001000100 : RayRectangle := box_00100100010.half false false

private def box_0010010001000 : RayRectangle := box_001001000100.half true false

private theorem check_0010010001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010010001000 :=
  adaptiveCornerCheck_omitted (r:=box_0010010001000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9387986332496,9387986332503),
    (9815995952123,9815995952130),
    (9723070854223,9723070854231)⟩,⟨(1223172958066,1223172958086),
    (4444444444440,4444444444509),
    (4761456152524,4761456152591)⟩,⟨(950598675321,950598675339),
    (3936112789734,3936112789804),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010010001001 : RayRectangle := box_001001000100.half true true

private theorem check_0010010001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010010001001 :=
  adaptiveCornerCheck_omitted (r:=box_0010010001001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9387986332496,9387986332503),
    (9815995952123,9815995952130),
    (9723070854223,9723070854231)⟩,⟨(1458978784957,1458978784979),
    (4761456152524,4761456152591),
    (5064145854069,5064145854135)⟩,⟨(1166645387911,1166645387931),
    (4279782806063,4279782806133),
    (4761456152524,4761456152591)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001001000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001000100 :=
  adaptiveCornerCheck_split box_001001000100 true check_0010010001000 check_0010010001001

private def box_001001000101 : RayRectangle := box_00100100010.half false true

private def pw124 := cornerPower qLo qHi (61/64:ℚ) (9267301907931,9267301907939) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (8877481/33554432:ℚ) (1215478642786,1215478642806) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (32470441/33554432:ℚ) (9492830647893,9492830647899) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (33065559/33554432:ℚ) (9770064110069,9770064110073) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (7304617/33554432:ℚ) (892304760129,892304760146) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw124,pw13,![pw125,pw126,pw127,pw128]⟩

private def pw129 := cornerPower qLo qHi (5/16:ℚ) (1582545579396,1582545579418) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw130 := cornerPower qLo qHi (10726333/33554432:ℚ) (1640477457357,1640477457380) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (32222141/33554432:ℚ) (9378033843840,9378033843847) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (33313859/33554432:ℚ) (9886602517824,9886602517828) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (9153469/33554432:ℚ) (1275912628464,1275912628485) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw124,pw129,![pw130,pw131,pw132,pw133]⟩

private def pw134 := cornerPower qLo qHi (10952731/33554432:ℚ) (1695694818313,1695694818336) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (31924251/33554432:ℚ) (9240991460344,9240991460352) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (33087461/33554432:ℚ) (9780323190442,9780323190446) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (8855579/33554432:ℚ) (1210729155352,1210729155372) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw91,pw129,![pw134,pw135,pw136,pw137]⟩

private def pw138 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.1)

private def gap17Cap : ℚ := cornerBlendUpper qHi (-61/64:ℚ) (-15/16:ℚ) pw100.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((-61/64:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw100 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap18Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (5/16:ℚ) pw33.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((5/16:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw33 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw139 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_001001000101 : Fin 3 → ℚ := ![(28611655/8388608:ℚ), (949491/262144:ℚ), (-11947965/1048576:ℚ)]

private def mixed_001001000101 : ℚ := (-182749/16384:ℚ)

private def form_001001000101 : CornerBilinear := cornerBilinearOf 0 shift_001001000101 mixed_001001000101

private theorem check_001001000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001001000101) (cross:=mixed_001001000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001001000101) (ps:=profiles) box_001001000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt25 pt21 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw139,pw47,pw54,pw53] (by decide +kernel) (gx:=gap17Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private theorem check_00100100010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100100010 :=
  adaptiveCornerCheck_split box_00100100010 false check_001001000100 check_001001000101

private def box_00100100011 : RayRectangle := box_0010010001.half true true

private def box_001001000110 : RayRectangle := box_00100100011.half false false

private theorem check_001001000110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001000110 :=
  adaptiveCornerCheck_omitted (r:=box_001001000110) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9387986332496,9387986332503),
    (9815995952123,9815995952130),
    (9723070854223,9723070854231)⟩,⟨(1840611287094,1840611287117),
    (5064145854069,5064145854135),
    (5634096291049,5634096291111)⟩,⟨(1520298809160,1520298809182),
    (4604886430369,4604886430437),
    (5354505562457,5354505562521)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001001000111 : RayRectangle := box_00100100011.half false true

private def box_0010010001110 : RayRectangle := box_001001000111.half true false

private theorem check_0010010001110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010010001110 :=
  adaptiveCornerCheck_omitted (r:=box_0010010001110) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9147194757498,9147194757506),
    (9723070854223,9723070854231),
    (9629511313651,9629511313660)⟩,⟨(1709780940572,1709780940595),
    (5064145854069,5064145854135),
    (5354505562457,5354505562521)⟩,⟨(1280681587941,1280681587962),
    (4444444444440,4444444444509),
    (4914454854596,4914454854663)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010010001111 : RayRectangle := box_001001000111.half true true

private theorem check_0010010001111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010010001111 :=
  adaptiveCornerCheck_omitted (r:=box_0010010001111) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9147194757498,9147194757506),
    (9723070854223,9723070854231),
    (9629511313651,9629511313660)⟩,⟨(1974967839573,1974967839597),
    (5354505562457,5354505562521),
    (5634096291049,5634096291111)⟩,⟨(1520298809160,1520298809182),
    (4761456152524,4761456152591),
    (5210760961746,5210760961811)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001001000111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001000111 :=
  adaptiveCornerCheck_split box_001001000111 true check_0010010001110 check_0010010001111

private theorem check_00100100011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100100011 :=
  adaptiveCornerCheck_split box_00100100011 false check_001001000110 check_001001000111

private theorem check_0010010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010010001 :=
  adaptiveCornerCheck_split box_0010010001 true check_00100100010 check_00100100011

private theorem check_001001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001000 :=
  adaptiveCornerCheck_split box_001001000 false check_0010010000 check_0010010001

private def box_001001001 : RayRectangle := box_00100100.half true true

private def box_0010010010 : RayRectangle := box_001001001.half false false

private theorem check_0010010010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010010010 :=
  adaptiveCornerCheck_omitted (r:=box_0010010010) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(2546421912146,2546421912172),
    (5354505562457,5354505562521),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010010011 : RayRectangle := box_001001001.half false true

private def box_00100100110 : RayRectangle := box_0010010011.half true false

private theorem check_00100100110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100100110 :=
  adaptiveCornerCheck_omitted (r:=box_00100100110) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(2398568731244,2398568731270),
    (5634096291049,5634096291111),
    (6165745954114,6165745954171)⟩,⟨(1974967839573,1974967839597),
    (5064145854069,5064145854135),
    (5904169184603,5904169184663)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00100100111 : RayRectangle := box_0010010011.half true true

private theorem check_00100100111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100100111 :=
  adaptiveCornerCheck_omitted (r:=box_00100100111) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(3009222285514,3009222285541),
    (6165745954114,6165745954171),
    (6666666666663,6666666666715)⟩,⟨(2546421912146,2546421912172),
    (5634096291049,5634096291111),
    (6419674209098,6419674209153)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010010011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010010011 :=
  adaptiveCornerCheck_split box_0010010011 true check_00100100110 check_00100100111

private theorem check_001001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001001 :=
  adaptiveCornerCheck_split box_001001001 false check_0010010010 check_0010010011

private theorem check_00100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100100 :=
  adaptiveCornerCheck_split box_00100100 true check_001001000 check_001001001

private def box_00100101 : RayRectangle := box_0010010.half false true

private def box_001001010 : RayRectangle := box_00100101.half true false

private def pw140 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.1)

private def pw141 := cornerPower qLo qHi (1602413/4194304:ℚ) (2176041832867,2176041832892) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (3961709/4194304:ℚ) (9135427115729,9135427115738) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (4164755/4194304:ℚ) (9888569213809,9888569213812) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (1340269/4194304:ℚ) (1639464085981,1639464086004) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw91,pw140,![pw141,pw142,pw143,pw144]⟩

private def pw145 := cornerPower qLo qHi (3370011/8388608:ℚ) (2356470458773,2356470458799) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (7564315/8388608:ℚ) (8487954010258,8487954010270) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (8164325/8388608:ℚ) (9579560847943,9579560847949) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (2321435/8388608:ℚ) (1305258490730,1305258490751) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw60,pw140,![pw145,pw146,pw147,pw148]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw33.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw33 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw149 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def shift_001001010 : Fin 3 → ℚ := ![(-4561551/16777216:ℚ), (-299023/1048576:ℚ), (1633273/2097152:ℚ)]

private def mixed_001001010 : ℚ := (228953/131072:ℚ)

private def form_001001010 : CornerBilinear := cornerBilinearOf 0 shift_001001010 mixed_001001010

private theorem check_001001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001001010) (cross:=mixed_001001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001001010) (ps:=profiles) box_001001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt27 pt22 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw149,pw47,pw54,pw139] (by decide +kernel) (gx:=gap15Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_001001011 : RayRectangle := box_00100101.half true true

private def box_0010010110 : RayRectangle := box_001001011.half false false

private def box_00100101100 : RayRectangle := box_0010010110.half true false

private def box_001001011000 : RayRectangle := box_00100101100.half false false

private theorem check_001001011000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001011000 :=
  adaptiveCornerCheck_omitted (r:=box_001001011000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8908720203670,8908720203680),
    (9629511313651,9629511313660),
    (9535302314482,9535302314493)⟩,⟨(2398568731244,2398568731270),
    (5634096291049,5634096291111),
    (6165745954114,6165745954171)⟩,⟨(1774751145532,1774751145556),
    (4914454854596,4914454854663),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001001011001 : RayRectangle := box_00100101100.half false true

private def pw150 := cornerPower qLo qHi (59/64:ℚ) (8790356821163,8790356821174) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (6524215/16777216:ℚ) (2238008058221,2238008058247) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (15699255/16777216:ℚ) (9000949615936,9000949615945) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (16544457/16777216:ℚ) (9781003928369,9781003928373) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (5213495/16777216:ℚ) (1568510401343,1568510401366) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw150,pw140,![pw151,pw152,pw153,pw154]⟩

private def pw155 := cornerPower qLo qHi (7/16:ℚ) (2697513854924,2697513854951) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw156 := cornerPower qLo qHi (14929203/33554432:ℚ) (2770433046132,2770433046159) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (31182131/33554432:ℚ) (8902834412856,8902834412866) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (33305293/33554432:ℚ) (9882573617448,9882573617452) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (12307763/33554432:ℚ) (2040030536354,2040030536379) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw150,pw155,![pw156,pw157,pw158,pw159]⟩

private def pw160 := cornerPower qLo qHi (29/32:ℚ) (8555388077909,8555388077921) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (6638967/16777216:ℚ) (2300717898506,2300717898532) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (15551863/16777216:ℚ) (8867380380497,8867380380508) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (16429705/16777216:ℚ) (9673697090386,9673697090391) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (5066103/16777216:ℚ) (1498810684958,1498810684980) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw160,pw140,![pw161,pw162,pw163,pw164]⟩

private def pw165 := cornerPower qLo qHi (15160677/33554432:ℚ) (2838823119922,2838823119949) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (30889317/33554432:ℚ) (8770693491445,8770693491456) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (33073819/33554432:ℚ) (9773932696570,9773932696575) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (12014949/33554432:ℚ) (1963642437183,1963642437207) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw160,pw155,![pw165,pw166,pw167,pw168]⟩

private def gap20Cap : ℚ := cornerBlendUpper qHi (-59/64:ℚ) (-29/32:ℚ) pw36.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((-59/64:ℚ):ℝ) ((-29/32:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw36 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap21Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (7/16:ℚ) pw34.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((7/16:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw34 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw169 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.1)

private def shift_001001011001 : Fin 3 → ℚ := ![(542517/4194304:ℚ), (11115/65536:ℚ), (-948427/1048576:ℚ)]

private def mixed_001001011001 : ℚ := (-985/8192:ℚ)

private def form_001001011001 : CornerBilinear := cornerBilinearOf 0 shift_001001011001 mixed_001001011001

private theorem check_001001011001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001011001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001001011001) (cross:=mixed_001001011001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001001011001) (ps:=profiles) box_001001011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt30 pt31 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw169,pw100,pw54,pw34] (by decide +kernel) (gx:=gap20Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_00100101100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100101100 :=
  adaptiveCornerCheck_split box_00100101100 false check_001001011000 check_001001011001

private def box_00100101101 : RayRectangle := box_0010010110.half true true

private theorem check_00100101101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100101101 :=
  adaptiveCornerCheck_omitted (r:=box_00100101101) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8790356821163,8790356821174),
    (9629511313651,9629511313660),
    (9440428223900,9440428223913)⟩,⟨(3009222285514,3009222285541),
    (6165745954114,6165745954171),
    (6666666666663,6666666666715)⟩,⟨(2254005459782,2254005459808),
    (5354505562457,5354505562521),
    (6165745954114,6165745954171)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010010110 :=
  adaptiveCornerCheck_split box_0010010110 true check_00100101100 check_00100101101

private def box_0010010111 : RayRectangle := box_001001011.half false true

private def pw170 := cornerPower qLo qHi (1065825/2097152:ℚ) (3420658927450,3420658927478) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (1917793/2097152:ℚ) (8678782228013,8678782228025) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (2079903/2097152:ℚ) (9869951367039,9869951367043) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (869217/2097152:ℚ) (2475991521667,2475991521693) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw160,pw3,![pw170,pw171,pw172,pw173]⟩

private def pw174 := cornerPower qLo qHi (2190077/4194304:ℚ) (3570448371716,3570448371743) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (3762941/4194304:ℚ) (8419702797624,8419702797637) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (4101379/4194304:ℚ) (9651133275198,9651133275204) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (1665789/4194304:ℚ) (2314018218654,2314018218680) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw60,pw3,![pw174,pw175,pw176,pw177]⟩

private def gap22Cap : ℚ := cornerBlendUpper qHi (-29/32:ℚ) (-7/8:ℚ) pw17.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((-29/32:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap23Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw34.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw34 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw178 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.1)

private def shift_0010010111 : Fin 3 → ℚ := ![(4005689/2097152:ℚ), (69881/32768:ℚ), (-2342997/524288:ℚ)]

private def mixed_0010010111 : ℚ := (-132653/32768:ℚ)

private def form_0010010111 : CornerBilinear := cornerBilinearOf 0 shift_0010010111 mixed_0010010111

private theorem check_0010010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010010111) (cross:=mixed_0010010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010010111) (ps:=profiles) box_0010010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt33 pt28 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw100,pw54,pw178] (by decide +kernel) (gx:=gap22Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private theorem check_001001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001011 :=
  adaptiveCornerCheck_split box_001001011 false check_0010010110 check_0010010111

private theorem check_00100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100101 :=
  adaptiveCornerCheck_split box_00100101 true check_001001010 check_001001011

private theorem check_0010010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010010 :=
  adaptiveCornerCheck_split box_0010010 false check_00100100 check_00100101

private def box_0010011 : RayRectangle := box_001001.half false true

private def pw179 := cornerPower qLo qHi (19125661/33554432:ℚ) (4102585641730,4102585641757) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (27514269/33554432:ℚ) (7301112671791,7301112671809) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (31205987/33554432:ℚ) (8913632237742,8913632237752) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (10737053/33554432:ℚ) (1643076776949,1643076776972) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw22,pw3,![pw179,pw180,pw181,pw182]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw33.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw33 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw183 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0010011 : Fin 3 → ℚ := ![(-315623/16777216:ℚ), (-44535/2097152:ℚ), (-818621/2097152:ℚ)]

private def mixed_0010011 : ℚ := (268321/524288:ℚ)

private def form_0010011 : CornerBilinear := cornerBilinearOf 0 shift_0010011 mixed_0010011

private theorem check_0010011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010011) (cross:=mixed_0010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010011) (ps:=profiles) box_0010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt34 pt23 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw183,pw100,pw54,pw149] (by decide +kernel) (gx:=gap9Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private theorem check_001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001 :=
  adaptiveCornerCheck_split box_001001 false check_0010010 check_0010011

private theorem check_00100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100 :=
  adaptiveCornerCheck_split box_00100 true check_001000 check_001001

private def box_00101 : RayRectangle := box_0010.half false true

private def box_001010 : RayRectangle := box_00101.half true false

private def pw184 := cornerPower qLo qHi (7805305/16777216:ℚ) (2973509867632,2973509867659) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (11999609/16777216:ℚ) (5879010945140,5879010945164) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (13166215/16777216:ℚ) (6810335484536,6810335484556) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (583303/16777216:ℚ) (48732197181,48732197186) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw184,pw185,pw186,pw187]⟩

private def gap25Cap : ℚ := 4*(pw31.cert.values.hi)

private theorem gap25 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_uniform pw31 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_001010 : Fin 3 → ℚ := ![(668167/8388608:ℚ), (584617/4194304:ℚ), (-1914133/2097152:ℚ)]

private def mixed_001010 : ℚ := (-158367/524288:ℚ)

private def form_001010 : CornerBilinear := cornerBilinearOf 0 shift_001010 mixed_001010

private theorem check_001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001010) (cross:=mixed_001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001010) (ps:=profiles) box_001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt23 pt9 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw169,pw36,pw36,pw53] (by decide +kernel) (gx:=gap4Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private def box_001011 : RayRectangle := box_00101.half true true

private def pw188 := cornerPower qLo qHi (23037219/33554432:ℚ) (5509905835998,5509905836023) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (27294429/33554432:ℚ) (7208868370674,7208868370693) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (6260003/33554432:ℚ) (698689816478,698689816494) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw188,pw188,pw189,pw190]⟩

private def pw191 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.1)

private def shift_001011 : Fin 3 → ℚ := ![(710647/16777216:ℚ), (63255/1048576:ℚ), (-3202579/4194304:ℚ)]

private def mixed_001011 : ℚ := (14863/1048576:ℚ)

private def form_001011 : CornerBilinear := cornerBilinearOf 0 shift_001011 mixed_001011

private theorem check_001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001011) (cross:=mixed_001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001011) (ps:=profiles) box_001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt35 pt36 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw191,pw17,pw100,pw139] (by decide +kernel) (gx:=gap4Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private theorem check_00101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101 :=
  adaptiveCornerCheck_split box_00101 true check_001010 check_001011

private theorem check_0010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_split box_0010 false check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private def box_001100 : RayRectangle := box_00110.half false false

private def box_0011000 : RayRectangle := box_001100.half true false

private def box_00110000 : RayRectangle := box_0011000.half false false

private def box_001100000 : RayRectangle := box_00110000.half true false

private def box_0011000000 : RayRectangle := box_001100000.half true false

private theorem check_0011000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011000000 :=
  adaptiveCornerCheck_omitted (r:=box_0011000000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(3669518874201,3669518874229),
    (6666666666663,6666666666715),
    (7142184228789,7142184228836)⟩,⟨(3333333333331,3333333333358),
    (6165745954114,6165745954171),
    (7142184228789,7142184228836)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0011000001 : RayRectangle := box_001100000.half true true

private theorem check_0011000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011000001 :=
  adaptiveCornerCheck_omitted (r:=box_0011000001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(4376936354876,4376936354903),
    (7142184228789,7142184228836),
    (7596218781107,7596218781148)⟩,⟨(4017478628693,4017478628721),
    (6666666666663,6666666666715),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100000 :=
  adaptiveCornerCheck_split box_001100000 true check_0011000000 check_0011000001

private def box_001100001 : RayRectangle := box_00110000.half true true

private def box_0011000010 : RayRectangle := box_001100001.half true false

private theorem check_0011000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011000010 :=
  adaptiveCornerCheck_omitted (r:=box_0011000010) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(5129342821721,5129342821747),
    (7596218781107,7596218781148),
    (8031758343689,8031758343724)⟩,⟨(4747636738191,4747636738218),
    (7142184228789,7142184228836),
    (8031758343689,8031758343724)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0011000011 : RayRectangle := box_001100001.half true true

private theorem check_0011000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011000011 :=
  adaptiveCornerCheck_omitted (r:=box_0011000011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(5924903518724,5924903518747),
    (8031758343689,8031758343724),
    (8451144436577,8451144436606)⟩,⟨(5521833861285,5521833861310),
    (7596218781107,7596218781148),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100001 :=
  adaptiveCornerCheck_split box_001100001 true check_0011000010 check_0011000011

private theorem check_00110000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110000 :=
  adaptiveCornerCheck_split box_00110000 true check_001100000 check_001100001

private def box_00110001 : RayRectangle := box_0011000.half false true

private def box_001100010 : RayRectangle := box_00110001.half true false

private def box_0011000100 : RayRectangle := box_001100010.half false false

private theorem check_0011000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011000100 :=
  adaptiveCornerCheck_omitted (r:=box_0011000100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8790356821163,8790356821174),
    (9629511313651,9629511313660),
    (9440428223900,9440428223913)⟩,⟨(4017478628693,4017478628721),
    (6666666666663,6666666666715),
    (7596218781107,7596218781148)⟩,⟨(3169748692871,3169748692899),
    (5904169184603,5904169184663),
    (7142184228789,7142184228836)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0011000101 : RayRectangle := box_001100010.half false true

private theorem check_0011000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011000101 :=
  adaptiveCornerCheck_omitted (r:=box_0011000101) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8322777298077,8322777298090),
    (9440428223900,9440428223913),
    (9248618931175,9248618931191)⟩,⟨(4017478628693,4017478628721),
    (6666666666663,6666666666715),
    (7596218781107,7596218781148)⟩,⟨(2851796025968,2851796025995),
    (5634096291049,5634096291111),
    (6907329645557,6907329645606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001100010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100010 :=
  adaptiveCornerCheck_split box_001100010 false check_0011000100 check_0011000101

private def box_001100011 : RayRectangle := box_00110001.half true true

private theorem check_001100011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100011 :=
  adaptiveCornerCheck_omitted (r:=box_001100011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(5521833861285,5521833861310),
    (7596218781107,7596218781148),
    (8451144436577,8451144436606)⟩,⟨(4376936354876,4376936354903),
    (6666666666663,6666666666715),
    (8031758343689,8031758343724)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00110001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110001 :=
  adaptiveCornerCheck_split box_00110001 true check_001100010 check_001100011

private theorem check_0011000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011000 :=
  adaptiveCornerCheck_split box_0011000 false check_00110000 check_00110001

private def box_0011001 : RayRectangle := box_001100.half true true

private def box_00110010 : RayRectangle := box_0011001.half false false

private def box_001100100 : RayRectangle := box_00110010.half true false

private def box_0011001000 : RayRectangle := box_001100100.half false false

private def box_00110010000 : RayRectangle := box_0011001000.half true false

private theorem check_00110010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110010000 :=
  adaptiveCornerCheck_omitted (r:=box_00110010000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(6762016379352,6762016379372),
    (8451144436577,8451144436606),
    (8856253776909,8856253776931)⟩,⟨(6548922897766,6548922897788),
    (8243344026051,8243344026083),
    (8856253776909,8856253776931)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00110010001 : RayRectangle := box_0011001000.half true true

private theorem check_00110010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110010001 :=
  adaptiveCornerCheck_omitted (r:=box_00110010001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(7639265736443,7639265736460),
    (8856253776909,8856253776931),
    (9248618931175,9248618931191)⟩,⟨(7416262031325,7416262031343),
    (8655380965571,8655380965596),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0011001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011001000 :=
  adaptiveCornerCheck_split box_0011001000 true check_00110010000 check_00110010001

private def box_0011001001 : RayRectangle := box_001100100.half false true

private theorem check_0011001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011001001 :=
  adaptiveCornerCheck_omitted (r:=box_0011001001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(7195706193738,7195706193757),
    (8451144436577,8451144436606),
    (9248618931175,9248618931191)⟩,⟨(6548922897766,6548922897788),
    (8031758343689,8031758343724),
    (9053944576526,9053944576545)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100100 :=
  adaptiveCornerCheck_split box_001100100 false check_0011001000 check_0011001001

private def box_001100101 : RayRectangle := box_00110010.half true true

private def box_0011001010 : RayRectangle := box_001100101.half false false

private def box_00110010100 : RayRectangle := box_0011001010.half false false

private def pw192 := cornerPower qLo qHi (14535675/16777216:ℚ) (7966748350083,7966748350098) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (16632827/16777216:ℚ) (9863937851370,9863937851374) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (16921605/16777216:ℚ) (10136748864391,10136748864395) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw0,pw60,![pw192,pw193,pw194,pw192]⟩

private def pw195 := cornerPower qLo qHi (32975059/33554432:ℚ) (9727715302750,9727715302755) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (34133805/33554432:ℚ) (10275048901153,10275048901158) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw195,pw195,pw196,pw195]⟩

private def pw197 := cornerPower qLo qHi (63/64:ℚ) (9753483836499,9753483836504) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (3662619/4194304:ℚ) (8066704960907,8066704960922) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (4121371/4194304:ℚ) (9725802553757,9725802553761) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (4201701/4194304:ℚ) (10027966531605,10027966531609) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (3597083/4194304:ℚ) (7839132952633,7839132952649) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw197,pw60,![pw198,pw199,pw200,pw201]⟩

private def pw202 := cornerPower qLo qHi (16604911/16777216:ℚ) (9837711181784,9837711181788) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (16342767/16777216:ℚ) (9592690902107,9592690902113) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (16949521/16777216:ℚ) (10163266742490,10163266742494) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw197,pw0,![pw202,pw203,pw204,pw203]⟩

private def pw205 := cornerPower (2-qHi) (2-qLo) (64/63:ℚ) (10065575659940,10065575659944) (by decide +kernel)

private def gap26Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-63/64:ℚ) pw205.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-63/64:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw205 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap27Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw17.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00110010100 : Fin 3 → ℚ := ![(2649429/16777216:ℚ), (68669/262144:ℚ), (-2136861/2097152:ℚ)]

private def mixed_00110010100 : ℚ := (-5161/32768:ℚ)

private def form_00110010100 : CornerBilinear := cornerBilinearOf 0 shift_00110010100 mixed_00110010100

private theorem check_00110010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110010100) (cross:=mixed_00110010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110010100) (ps:=profiles) box_00110010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt39 pt40 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw54,pw54,pw81,pw54] (by decide +kernel) (gx:=gap26Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private def box_00110010101 : RayRectangle := box_0011001010.half false true

private theorem check_00110010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110010101 :=
  adaptiveCornerCheck_omitted (r:=box_00110010101) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9631079216065,9631079216070),
    (9908301040253,9908301040258),
    (9815995952123,9815995952130)⟩,⟨(9027666856548,9027666856557),
    (9248618931175,9248618931191),
    (10000000000000,10000000000000)⟩,⟨(8672578755516,8672578755527),
    (9053944576526,9053944576545),
    (9908301040253,9908301040258)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0011001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011001010 :=
  adaptiveCornerCheck_split box_0011001010 false check_00110010100 check_00110010101

private def box_0011001011 : RayRectangle := box_001100101.half false true

private theorem check_0011001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011001011 :=
  adaptiveCornerCheck_omitted (r:=box_0011001011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(9027666856548,9027666856557),
    (9248618931175,9248618931191),
    (10000000000000,10000000000000)⟩,⟨(8322777298077,8322777298090),
    (8856253776909,8856253776931),
    (9815995952123,9815995952130)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100101 :=
  adaptiveCornerCheck_split box_001100101 false check_0011001010 check_0011001011

private theorem check_00110010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110010 :=
  adaptiveCornerCheck_split box_00110010 true check_001100100 check_001100101

private def box_00110011 : RayRectangle := box_0011001.half false true

private def box_001100110 : RayRectangle := box_00110011.half true false

private theorem check_001100110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100110 :=
  adaptiveCornerCheck_omitted (r:=box_001100110) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(7195706193738,7195706193757),
    (8451144436577,8451144436606),
    (9248618931175,9248618931191)⟩,⟨(5924903518724,5924903518747),
    (7596218781107,7596218781148),
    (8856253776909,8856253776931)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001100111 : RayRectangle := box_00110011.half true true

private theorem check_001100111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100111 :=
  adaptiveCornerCheck_omitted (r:=box_001100111) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(9027666856548,9027666856557),
    (9248618931175,9248618931191),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00110011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110011 :=
  adaptiveCornerCheck_split box_00110011 true check_001100110 check_001100111

private theorem check_0011001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011001 :=
  adaptiveCornerCheck_split box_0011001 false check_00110010 check_00110011

private theorem check_001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100 :=
  adaptiveCornerCheck_split box_001100 true check_0011000 check_0011001

private def box_001101 : RayRectangle := box_00110.half false true

private def box_0011010 : RayRectangle := box_001101.half true false

private def box_00110100 : RayRectangle := box_0011010.half false false

private def box_001101000 : RayRectangle := box_00110100.half true false

private def pw206 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw207 := cornerPower qLo qHi (5333931/8388608:ℚ) (4878979579939,4878979579966) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (7431083/8388608:ℚ) (8252225360273,8252225360286) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (8297557/8388608:ℚ) (9828513155236,9828513155240) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (4285355/8388608:ℚ) (3448748561763,3448748561791) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw60,pw206,![pw207,pw208,pw209,pw210]⟩

private def pw211 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw212 := cornerPower qLo qHi (18459305/33554432:ℚ) (3878354266761,3878354266789) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (28945065/33554432:ℚ) (7911966815700,7911966815716) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (31872343/33554432:ℚ) (9217187758163,9217187758171) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (12167849/33554432:ℚ) (2003396141385,2003396141409) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw211,pw3,![pw212,pw213,pw214,pw215]⟩

private def pw216 := cornerPower qLo qHi (22285957/33554432:ℚ) (5227844701949,5227844701975) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (28577413/33554432:ℚ) (7753277904876,7753277904893) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (32239995/33554432:ℚ) (9386271094753,9386271094760) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (15994501/33554432:ℚ) (3090238796127,3090238796155) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw211,pw206,![pw216,pw217,pw218,pw219]⟩

private def pw220 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def gap28Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-13/16:ℚ) pw220.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw220 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap29Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw14.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001101000 : Fin 3 → ℚ := ![(1010925/8388608:ℚ), (156063/1048576:ℚ), (-469893/524288:ℚ)]

private def mixed_001101000 : ℚ := (-1443/16384:ℚ)

private def form_001101000 : CornerBilinear := cornerBilinearOf 0 shift_001101000 mixed_001101000

private theorem check_001101000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001101000) (cross:=mixed_001101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001101000) (ps:=profiles) box_001101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt42 pt43 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw191,pw36,pw54,pw37] (by decide +kernel) (gx:=gap28Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private def box_001101001 : RayRectangle := box_00110100.half true true

private theorem check_001101001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001101001 :=
  adaptiveCornerCheck_omitted (r:=box_001101001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(5521833861285,5521833861310),
    (7596218781107,7596218781148),
    (8451144436577,8451144436606)⟩,⟨(3669518874201,3669518874229),
    (6165745954114,6165745954171),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00110100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110100 :=
  adaptiveCornerCheck_split box_00110100 true check_001101000 check_001101001

private def box_00110101 : RayRectangle := box_0011010.half false true

private def pw221 := cornerPower qLo qHi (26136099/33554432:ℚ) (6730031636549,6730031636570) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (28233251/33554432:ℚ) (7605805989121,7605805989138) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (32584157/33554432:ℚ) (9545577011210,9545577011216) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (19844643/33554432:ℚ) (4349702869067,4349702869094) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw211,pw22,![pw221,pw222,pw223,pw224]⟩

private def pw225 := cornerPower qLo qHi (6775163/8388608:ℚ) (7127919522447,7127919522466) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (7904901/8388608:ℚ) (9101612157327,9101612157335) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (4678011/8388608:ℚ) (3962854091113,3962854091141) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw22,pw22,![pw225,pw225,pw226,pw227]⟩

private def gap30Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-3/4:ℚ) pw32.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap31Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw14.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00110101 : Fin 3 → ℚ := ![(12761993/16777216:ℚ), (489307/524288:ℚ), (-7359051/4194304:ℚ)]

private def mixed_00110101 : ℚ := (-298197/262144:ℚ)

private def form_00110101 : CornerBilinear := cornerBilinearOf 0 shift_00110101 mixed_00110101

private theorem check_00110101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110101) (cross:=mixed_00110101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110101) (ps:=profiles) box_00110101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt45 pt35 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw220,pw17,pw54,pw183] (by decide +kernel) (gx:=gap30Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private theorem check_0011010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011010 :=
  adaptiveCornerCheck_split box_0011010 false check_00110100 check_00110101

private def box_0011011 : RayRectangle := box_001101.half true true

private def box_00110110 : RayRectangle := box_0011011.half false false

private def box_001101100 : RayRectangle := box_00110110.half true false

private theorem check_001101100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001101100 :=
  adaptiveCornerCheck_omitted (r:=box_001101100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(7195706193738,7195706193757),
    (8451144436577,8451144436606),
    (9248618931175,9248618931191)⟩,⟨(5129342821721,5129342821747),
    (7142184228789,7142184228836),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001101101 : RayRectangle := box_00110110.half true true

private theorem check_001101101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001101101 :=
  adaptiveCornerCheck_omitted (r:=box_001101101) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(9027666856548,9027666856557),
    (9248618931175,9248618931191),
    (10000000000000,10000000000000)⟩,⟨(6762016379352,6762016379372),
    (8031758343689,8031758343724),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00110110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110110 :=
  adaptiveCornerCheck_split box_00110110 true check_001101100 check_001101101

private def box_00110111 : RayRectangle := box_0011011.half false true

private theorem check_00110111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110111 :=
  adaptiveCornerCheck_omitted (r:=box_00110111) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6762016379352,6762016379372),
    (8856253776909,8856253776931),
    (8451144436577,8451144436606)⟩,⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(5129342821721,5129342821747),
    (6666666666663,6666666666715),
    (8856253776909,8856253776931)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0011011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011011 :=
  adaptiveCornerCheck_split box_0011011 false check_00110110 check_00110111

private theorem check_001101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001101 :=
  adaptiveCornerCheck_split box_001101 true check_0011010 check_0011011

private theorem check_00110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_split box_00110 false check_001100 check_001101

private def box_00111 : RayRectangle := box_0011.half false true

private def pw228 := cornerPower qLo qHi (34859153/33554432:ℚ) (10623264063843,10623264063851) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (26470545/33554432:ℚ) (6867038043284,6867038043305) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (32249711/33554432:ℚ) (9390754860369,9390754860376) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw22,pw0,![pw228,pw229,pw230,pw229]⟩

private def pw231 := cornerPower qLo qHi (1212959/1048576:ℚ) (12596296301276,12596296301299) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (688671/1048576:ℚ) (5135759518670,5135759518696) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (884193/1048576:ℚ) (7631835908333,7631835908350) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw231,pw232,pw233,pw232]⟩

private def gap32Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00111 : Fin 3 → ℚ := ![(55697/524288:ℚ), (326723/4194304:ℚ), (-7476815/8388608:ℚ)]

private def mixed_00111 : ℚ := (-43977/2097152:ℚ)

private def form_00111 : CornerBilinear := cornerBilinearOf 0 shift_00111 mixed_00111

private theorem check_00111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111) (cross:=mixed_00111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111) (ps:=profiles) box_00111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt47 pt37 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw15,pw47,pw220] (by decide +kernel) (gx:=gap4Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private theorem check_0011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011 :=
  adaptiveCornerCheck_split box_0011 false check_00110 check_00111

private theorem check_001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001 :=
  adaptiveCornerCheck_split box_001 true check_0010 check_0011

private theorem check_00 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_split box_00 true check_000 check_001

private def box_01 : RayRectangle := box_0.half false true

private def box_010 : RayRectangle := box_01.half true false

private def pw234 := cornerPower qLo qHi (6630363/16777216:ℚ) (2295993814913,2295993814939) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (10146853/16777216:ℚ) (4506738650690,4506738650717) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (23407579/16777216:ℚ) (16952883992317,16952883992381) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw38,pw0,![pw234,pw235,pw234,pw236]⟩

private def pw237 := cornerPower qLo qHi (1973113/4194304:ℚ) (3026301449712,3026301449739) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (2221191/4194304:ℚ) (3651178482761,3651178482789) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw38,pw38,![pw237,pw237,pw238,pw238]⟩

private def gap33Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap33 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw239 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.1)

private def pw240 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.1)

private def pw241 := cornerPower (2-qHi) (2-qLo) (32/45:ℚ) (8680575036273,8680575036307) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.1)

private def shift_010 : Fin 3 → ℚ := ![(124039/2097152:ℚ), (206303/2097152:ℚ), (-6134207/8388608:ℚ)]

private def mixed_010 : ℚ := (-690001/8388608:ℚ)

private def form_010 : CornerBilinear := cornerBilinearOf 0 shift_010 mixed_010

private theorem check_010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010) (cross:=mixed_010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010) (ps:=profiles) box_010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt9 pt49 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw239,pw36,pw240,pw241] (by decide +kernel) (gx:=gap5Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def pw242 := cornerPower qLo qHi (2987839/8388608:ℚ) (1947195105249,1947195105274) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (5084991/8388608:ℚ) (4523031468627,4523031468654) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (5400769/8388608:ℚ) (4976234165499,4976234165525) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (3303617/8388608:ℚ) (2283312458319,2283312458344) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw13,pw38,![pw242,pw243,pw244,pw245]⟩

private def pw246 := cornerPower qLo qHi (42847585/33554432:ℚ) (14732813913876,14732813913917) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (17681761/33554432:ℚ) (3622636828386,3622636828414) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (24261279/33554432:ℚ) (5981084045987,5981084046010) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw246,pw247,pw248,pw247]⟩

private def gap34Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap34 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw249 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.1)

private def shift_0110 : Fin 3 → ℚ := ![(274003/4194304:ℚ), (58057/524288:ℚ), (-7211031/8388608:ℚ)]

private def mixed_0110 : ℚ := (-303049/4194304:ℚ)

private def form_0110 : CornerBilinear := cornerBilinearOf 0 shift_0110 mixed_0110

private theorem check_0110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110) (cross:=mixed_0110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110) (ps:=profiles) box_0110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt48 pt51 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw249,pw32,pw15,pw191] (by decide +kernel) (gx:=gap2Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

private def box_0111 : RayRectangle := box_011.half false true

private def pw250 := cornerPower qLo qHi (46973195/33554432:ℚ) (17043679268421,17043679268485) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (13418763/33554432:ℚ) (2339513915471,2339513915496) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (20135669/33554432:ℚ) (4451239365657,4451239365685) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw38,pw0,![pw250,pw251,pw252,pw251]⟩

private def shift_0111 : Fin 3 → ℚ := ![(124039/2097152:ℚ), (90189/1048576:ℚ), (-14411075/16777216:ℚ)]

private def mixed_0111 : ℚ := (-146031/2097152:ℚ)

private def form_0111 : CornerBilinear := cornerBilinearOf 0 shift_0111 mixed_0111

private theorem check_0111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111) (cross:=mixed_0111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111) (ps:=profiles) box_0111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt51 pt52 pt50 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw241,pw239,pw32,pw37] (by decide +kernel) (gx:=gap3Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

private theorem check_011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 false check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 true check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def pw253 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw254 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pt54 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw253,pw253,pw253,pw254]⟩

private def pw255 := cornerPower qLo qHi (66169497/33554432:ℚ) (29337157251162,29337157251377) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (939367/33554432:ℚ) (34569142307,34569142311) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw255,pw256,pw256,pw256]⟩

private def gap35Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap35 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw257 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_1 : Fin 3 → ℚ := ![(-158037/33554432:ℚ), (1071399/33554432:ℚ), (-26679489/33554432:ℚ)]

private def mixed_1 : ℚ := (-5909571/33554432:ℚ)

private def form_1 : CornerBilinear := cornerBilinearOf 0 shift_1 mixed_1

private theorem check_1 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1) (cross:=mixed_1)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1) (ps:=profiles) box_1 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt49 pt53 pt54 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw257,pw239,pw239,pw257] (by decide +kernel) (gx:=gap34Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private theorem check_root : AdaptiveCornerCheck 0 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 12 → Fin 4 → ℚ := ![![(607/7920:ℚ), (7063/15840:ℚ), (2521/5280:ℚ), (0:ℚ)], ![(607/8000:ℚ), (7063/16000:ℚ), (7563/16000:ℚ), (1/100:ℚ)], ![(397/5280:ℚ), (1181/2640:ℚ), (2521/5280:ℚ), (0:ℚ)], ![(1191/16000:ℚ), (3543/8000:ℚ), (7563/16000:ℚ), (1/100:ℚ)], ![(607/7920:ℚ), (289/660:ℚ), (769/1584:ℚ), (0:ℚ)], ![(607/8000:ℚ), (867/2000:ℚ), (769/1600:ℚ), (1/100:ℚ)], ![(2/33:ℚ), (1181/2640:ℚ), (433/880:ℚ), (0:ℚ)], ![(3/50:ℚ), (3543/8000:ℚ), (3897/8000:ℚ), (1/100:ℚ)], ![(133/1980:ℚ), (289/660:ℚ), (49/99:ℚ), (0:ℚ)], ![(133/2000:ℚ), (867/2000:ℚ), (49/100:ℚ), (1/100:ℚ)], ![(2/33:ℚ), (4/9:ℚ), (49/99:ℚ), (0:ℚ)], ![(3/50:ℚ), (11/25:ℚ), (49/100:ℚ), (1/100:ℚ)]]

def coeffs : Fin 12 → Fin 3 → ℚ := ![![(2521/5280:ℚ), (7063/15840:ℚ), (607/7920:ℚ)], ![(980836051/2097152000:ℚ), (3746779099/8388608000:ℚ), (718484697/8388608000:ℚ)], ![(2521/5280:ℚ), (1181/2640:ℚ), (397/5280:ℚ)], ![(3923300739/8388608000:ℚ), (3758875833/8388608000:ℚ), (176607857/2097152000:ℚ)], ![(769/1584:ℚ), (289/660:ℚ), (607/7920:ℚ)], ![(15946669/33554432:ℚ), (460418741/1048576000:ℚ), (359295411/4194304000:ℚ)], ![(433/880:ℚ), (1181/2640:ℚ), (2/33:ℚ)], ![(4043582207/8388608000:ℚ), (3759604123/8388608000:ℚ), (58542167/838860800:ℚ)], ![(49/99:ℚ), (289/660:ℚ), (133/1980:ℚ)], ![(16233509/33554432:ℚ), (3690283133/8388608000:ℚ), (639947617/8388608000:ℚ)], ![(49/99:ℚ), (4/9:ℚ), (2/33:ℚ)], ![(32541689/67108864:ℚ), (747095041/1677721600:ℚ), (58542167/838860800:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 12, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 0 x y) h := by
  have hX : box_root.horizontal.Contains x := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hx
  have hY : box_root.vertical.Contains y := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hy
  obtain ⟨h,H⟩ := check_root x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaExplicitHighZeroBox10100101Ray0
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaExplicitHighZeroBox10101000Ray0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(607/7920:ℚ), (911/1980:ℚ), (1223/2640:ℚ), (0:ℚ)],![(1223/2640:ℚ), (911/1980:ℚ), (607/7920:ℚ)]⟩,
  ⟨![(607/8000:ℚ), (911/2000:ℚ), (3669/8000:ℚ), (1/100:ℚ)],![(3836451009/8388608000:ℚ), (3833388159/8388608000:ℚ), (11230763/131072000:ℚ)]⟩,
  ⟨![(607/7920:ℚ), (223/495:ℚ), (749/1584:ℚ), (0:ℚ)],![(749/1584:ℚ), (223/495:ℚ), (607/7920:ℚ)]⟩,
  ⟨![(607/8000:ℚ), (223/500:ℚ), (749/1600:ℚ), (1/100:ℚ)],![(783258211/1677721600:ℚ), (3753548233/8388608000:ℚ), (89846089/1048576000:ℚ)]⟩,
  ⟨![(59/880:ℚ), (911/1980:ℚ), (749/1584:ℚ), (0:ℚ)],![(749/1584:ℚ), (911/1980:ℚ), (59/880:ℚ)]⟩,
  ⟨![(531/8000:ℚ), (911/2000:ℚ), (749/1600:ℚ), (1/100:ℚ)],![(391578927/838860800:ℚ), (3833614649/8388608000:ℚ), (639204081/8388608000:ℚ)]⟩
]

private def profiles : List CornerProfile := rayProfiles.map (fun p => cornerProfileOf 0 p.weights p.coefficients)

private theorem hp : profiles.Forall (fun p => p.Nonneg) := by decide +kernel

private theorem qloPos : 0 < qLo := by norm_num [qLo]

private theorem qhiTwo : qHi < 2 := by norm_num [qHi]

private theorem qBounds : (qLo:ℝ) ≤ criticalQ ∧ criticalQ ≤ (qHi:ℝ) :=
  criticalQ_tight_rational_bounds

private theorem qOne : 1 < criticalQ :=
  (show (1:ℝ) < (qLo:ℝ) by norm_num [qLo]).trans_le qBounds.1

private theorem qTwo : criticalQ ≤ 2 :=
  qBounds.2.trans (by norm_num [qHi])

private theorem qloOne : 1 ≤ qLo := by norm_num [qLo]

private theorem qloStrict : 1 < qLo := by norm_num [qLo]

private theorem hOmitted : rayProfiles.Forall RayProfile.OmittedCoherent := by decide +kernel

private def box_root : RayRectangle := RayRectangle.root

private def box_0 : RayRectangle := box_root.half false false

private def box_00 : RayRectangle := box_0.half false false

private def box_000 : RayRectangle := box_00.half true false

private def box_0000 : RayRectangle := box_000.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.1)

private def pw1 := cornerPower qLo qHi (1812231/2097152:ℚ) (7933913428621,7933913428636) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (2382073/2097152:ℚ) (12237375886890,12237375886910) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw1,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (HlawkaLower.criticalCornerPowers.1.1)

private def pw4 := cornerPower qLo qHi (13757465/33554432:ℚ) (2433796892681,2433796892708) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (36574183/33554432:ℚ) (11463488842629,11463488842643) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (30534681/33554432:ℚ) (8611632267978,8611632267990) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (10600075/16777216:ℚ) (4829933036147,4829933036174) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (14565749/16777216:ℚ) (7992889141701,7992889141716) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (18988683/16777216:ℚ) (12168338340196,12168338340215) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw8,pw7,pw9]⟩

private def pw10 := cornerPower qLo qHi (6220255/33554432:ℚ) (691671448276,691671448291) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (27334177/33554432:ℚ) (7225514461423,7225514461442) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (22997471/33554432:ℚ) (5494845691883,5494845691909) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw12,pw12]⟩

private def pw13 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (HlawkaLower.criticalCornerPowers.1.2.2.2.1)

private def pw14 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.1)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw16 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw17 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.1)

private def shift_0000 : Fin 3 → ℚ := ![(369351/8388608:ℚ), (554867/4194304:ℚ), (-6332951/8388608:ℚ)]

private def mixed_0000 : ℚ := (8073/131072:ℚ)

private def form_0000 : CornerBilinear := cornerBilinearOf 0 shift_0000 mixed_0000

private theorem check_0000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000) (cross:=mixed_0000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000) (ps:=profiles) box_0000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw16,pw17,pw16] (by decide +kernel) (gx:=gap0Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_0001 : RayRectangle := box_000.half true true

private def box_00010 : RayRectangle := box_0001.half false false

private def box_000100 : RayRectangle := box_00010.half true false

private def pw18 := cornerPower qLo qHi (798603/4194304:ℚ) (721615077224,721615077239) (by decide +kernel)

private def pw19 := cornerPower qLo qHi (4444277/4194304:ℚ) (10960942080863,10960942080872) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (3944331/4194304:ℚ) (9071995293546,9071995293555) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw18,pw19,pw20,pw18]⟩

private def pw21 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw22 := cornerPower qLo qHi (4902785/16777216:ℚ) (1422954178004,1422954178026) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (16068735/16777216:ℚ) (9339005776036,9339005776043) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (13291393/16777216:ℚ) (6913245817146,6913245817167) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (9097089/16777216:ℚ) (3790437203043,3790437203071) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw21,pw3,![pw22,pw23,pw24,pw25]⟩

private def pw26 := cornerPower qLo qHi (1342349/16777216:ℚ) (182610953568,182610953576) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (15434867/16777216:ℚ) (8761882124246,8761882124257) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (13925261/16777216:ℚ) (7443039080067,7443039080084) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (5536653/16777216:ℚ) (1725376980024,1725376980047) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw21,pw13,![pw26,pw27,pw28,pw29]⟩

private def pw30 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.1)

private def pw31 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap1Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw31.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw31 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw32 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap2Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw32.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw33 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.1)

private def pw34 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw35 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.1)

private def pw36 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.1)

private def shift_000100 : Fin 3 → ℚ := ![(1971971/16777216:ℚ), (737947/4194304:ℚ), (-2183261/4194304:ℚ)]

private def mixed_000100 : ℚ := (247769/1048576:ℚ)

private def form_000100 : CornerBilinear := cornerBilinearOf 0 shift_000100 mixed_000100

private theorem check_000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100) (cross:=mixed_000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100) (ps:=profiles) box_000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw33,pw34,pw35,pw36] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_000101 : RayRectangle := box_00010.half true true

private def box_0001010 : RayRectangle := box_000101.half true false

private def pw37 := cornerPower qLo qHi (2868795/33554432:ℚ) (202852425382,202852425391) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (34879941/33554432:ℚ) (10633306719746,10633306719754) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (32228923/33554432:ℚ) (9381162522160,9381162522167) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw0,pw30,![pw37,pw38,pw39,pw37]⟩

private def pw40 := cornerPower qLo qHi (101999/16777216:ℚ) (3072745500,3072745504) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (14782063/16777216:ℚ) (8181841825611,8181841825625) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (14578065/16777216:ℚ) (8003603521014,8003603521029) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (4092305/16777216:ℚ) (1068590265557,1068590265576) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw21,pw30,![pw40,pw41,pw42,pw43]⟩

private def pw44 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.1)

private def pw45 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw45.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw46 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def pw47 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.1)

private def pw48 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0001010 : Fin 3 → ℚ := ![(3180071/8388608:ℚ), (438211/1048576:ℚ), (1102455/2097152:ℚ)]

private def mixed_0001010 : ℚ := (631333/524288:ℚ)

private def form_0001010 : CornerBilinear := cornerBilinearOf 0 shift_0001010 mixed_0001010

private theorem check_0001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001010) (cross:=mixed_0001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001010) (ps:=profiles) box_0001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt7 pt6 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw46,pw47,pw35,pw48] (by decide +kernel) (gx:=gap1Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_0001011 : RayRectangle := box_000101.half true true

private def box_00010110 : RayRectangle := box_0001011.half false false

private def box_000101100 : RayRectangle := box_00010110.half true false

private def pw49 := cornerPower qLo qHi (152131/4194304:ℚ) (52113849322,52113849327) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (4304317/4194304:ℚ) (10418899841895,10418899841901) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (4084291/4194304:ℚ) (9587478823913,9587478823919) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw0,pw44,![pw49,pw50,pw51,pw49]⟩

private def pw52 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.1)

private def pw53 := cornerPower qLo qHi (67749/2097152:ℚ) (43376406972,43376406977) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (2029403/2097152:ℚ) (9492833891473,9492833891479) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (1902757/2097152:ℚ) (8571182729419,8571182729431) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (329893/2097152:ℚ) (533172915777,533172915790) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw52,pw30,![pw53,pw54,pw55,pw56]⟩

private def pw57 := cornerPower qLo qHi (9913/2097152:ℚ) (2062001083,2062001086) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (1975993/2097152:ℚ) (9099916876435,9099916876444) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (1956167/2097152:ℚ) (8955629616719,8955629616728) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (252231/2097152:ℚ) (348418854944,348418854955) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw52,pw44,![pw57,pw58,pw59,pw60]⟩

private def gap4Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-7/8:ℚ) pw15.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw15 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw61 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.1)

private def pw62 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.1)

private def gap5Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw62.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw62 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw63 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (HlawkaLower.criticalCornerPowers.2.1.2.1)

private def pw64 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.1)

private def pw65 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (HlawkaLower.criticalCornerPowers.2.1.1)

private def shift_000101100 : Fin 3 → ℚ := ![(8610509/16777216:ℚ), (1130651/2097152:ℚ), (2670069/1048576:ℚ)]

private def mixed_000101100 : ℚ := (409155/131072:ℚ)

private def form_000101100 : CornerBilinear := cornerBilinearOf 0 shift_000101100 mixed_000101100

private theorem check_000101100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000101100) (cross:=mixed_000101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000101100) (ps:=profiles) box_000101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt9 pt10 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw63,pw47,pw64,pw65] (by decide +kernel) (gx:=gap4Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_000101101 : RayRectangle := box_00010110.half true true

private def box_0001011010 : RayRectangle := box_000101101.half false false

private def box_00010110100 : RayRectangle := box_0001011010.half true false

private def pw66 := cornerPower qLo qHi (231779/16777216:ℚ) (11285768165,11285768169) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (17069725/16777216:ℚ) (10277742315307,10277742315312) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (16484707/16777216:ℚ) (9725076016701,9725076016705) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw0,pw61,![pw66,pw67,pw68,pw66]⟩

private def pw69 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw70 := cornerPower qLo qHi (190667/16777216:ℚ) (8281873648,8281873652) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (16586549/16777216:ℚ) (9820474407990,9820474407995) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (15919307/16777216:ℚ) (9201732636158,9201732636167) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (1239243/16777216:ℚ) (160884575784,160884575792) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw69,pw44,![pw70,pw71,pw72,pw73]⟩

private def pw74 := cornerPower qLo qHi (31873/8388608:ℚ) (1458705532,1458705536) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (8158337/8388608:ℚ) (9568427317101,9568427317107) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (8094591/8388608:ℚ) (9450200463992,9450200463999) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (492415/8388608:ℚ) (111774504266,111774504272) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw69,pw61,![pw74,pw75,pw76,pw77]⟩

private def gap6Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-15/16:ℚ) pw17.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw78 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.1)

private def pw79 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.1)

private def gap7Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw79.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw79 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw80 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.1)

private def shift_00010110100 : Fin 3 → ℚ := ![(2736277/4194304:ℚ), (351095/524288:ℚ), (1842711/262144:ℚ)]

private def mixed_00010110100 : ℚ := (30583/4096:ℚ)

private def form_00010110100 : CornerBilinear := cornerBilinearOf 0 shift_00010110100 mixed_00010110100

private theorem check_00010110100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00010110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010110100) (cross:=mixed_00010110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010110100) (ps:=profiles) box_00010110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt12 pt13 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw80,pw64,pw63] (by decide +kernel) (gx:=gap6Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_00010110101 : RayRectangle := box_0001011010.half true true

private def box_000101101010 : RayRectangle := box_00010110101.half false false

private def box_0001011010100 : RayRectangle := box_000101101010.half true false

private theorem check_0001011010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001011010100 :=
  adaptiveCornerCheck_omitted (r:=box_0001011010100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(26083779124,26083779128),
    (1316872427980,1316872428031),
    (877914951986,877914952028)⟩,⟨(58612799235,58612799240),
    (1975308641971,1975308642033),
    (877914951986,877914952028)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001011010101 : RayRectangle := box_000101101010.half true true

private theorem check_0001011010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001011010101 :=
  adaptiveCornerCheck_omitted (r:=box_0001011010101) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(4572473707,4572473710),
    (877914951986,877914952028),
    (0,0)⟩,⟨(26083779124,26083779128),
    (1669361864012,1669361864069),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000101101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000101101010 :=
  adaptiveCornerCheck_split box_000101101010 true check_0001011010100 check_0001011010101

private def box_000101101011 : RayRectangle := box_00010110101.half false true

private def pw81 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (69847/16777216:ℚ) (1686096512,1686096515) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (16707369/16777216:ℚ) (9934095145951,9934095145955) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (16322775/16777216:ℚ) (9574098536287,9574098536293) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (594135/16777216:ℚ) (50174298870,50174298875) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw81,pw61,![pw82,pw83,pw84,pw85]⟩

private def pw86 := cornerPower qLo qHi (0:ℚ) (0,0) (HlawkaLower.criticalCornerPowers.1.2.2.1)

private def pw87 := cornerPower qLo qHi (375635/33554432:ℚ) (8086559255,8086559258) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (32881491/33554432:ℚ) (9684002275403,9684002275408) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (33178797/33554432:ℚ) (9823148558863,9823148558867) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (672941/33554432:ℚ) (20374812223,20374812227) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw81,pw86,![pw87,pw88,pw89,pw90]⟩

private def pw91 := cornerPower qLo qHi (400947/16777216:ℚ) (26901259864,26901259868) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (16129587/16777216:ℚ) (9395122630533,9395122630540) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (16376269/16777216:ℚ) (9623877272150,9623877272155) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (647629/16777216:ℚ) (57520695968,57520695973) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw69,pw86,![pw91,pw92,pw93,pw94]⟩

private def gap8Cap : ℚ := cornerBlendUpper qHi (-31/32:ℚ) (-15/16:ℚ) pw17.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-31/32:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap9Cap : ℚ := 4*(pw78.cert.values.hi)

private theorem gap9 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_uniform pw78 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_000101101011 : Fin 3 → ℚ := ![(99611/524288:ℚ), (98029/524288:ℚ), (-76911/8192:ℚ)]

private def mixed_000101101011 : ℚ := (-159073/16384:ℚ)

private def form_000101101011 : CornerBilinear := cornerBilinearOf 0 shift_000101101011 mixed_000101101011

private theorem check_000101101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000101101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000101101011) (cross:=mixed_000101101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000101101011) (ps:=profiles) box_000101101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt16 pt14 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw79,pw64,pw64,pw62] (by decide +kernel) (gx:=gap8Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_00010110101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00010110101 :=
  adaptiveCornerCheck_split box_00010110101 false check_000101101010 check_000101101011

private theorem check_0001011010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001011010 :=
  adaptiveCornerCheck_split box_0001011010 true check_00010110100 check_00010110101

private def box_0001011011 : RayRectangle := box_000101101.half false true

private def pw95 := cornerPower qLo qHi (406855/8388608:ℚ) (82596690973,82596690978) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (7746887/8388608:ℚ) (8814941809319,8814941809329) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (7981753/8388608:ℚ) (9242258220036,9242258220044) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (641721/8388608:ℚ) (170073707407,170073707415) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw52,pw86,![pw95,pw96,pw97,pw98]⟩

private def gap10Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-7/8:ℚ) pw15.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw15 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap11Cap : ℚ := 4*(pw61.cert.values.hi)

private theorem gap11 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_uniform pw61 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0001011011 : Fin 3 → ℚ := ![(224527/1048576:ℚ), (111525/524288:ℚ), (-1104603/262144:ℚ)]

private def mixed_0001011011 : ℚ := (-17849/4096:ℚ)

private def form_0001011011 : CornerBilinear := cornerBilinearOf 0 shift_0001011011 mixed_0001011011

private theorem check_0001011011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001011011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001011011) (cross:=mixed_0001011011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001011011) (ps:=profiles) box_0001011011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt17 pt11 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw64,pw64,pw45] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private theorem check_000101101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000101101 :=
  adaptiveCornerCheck_split box_000101101 false check_0001011010 check_0001011011

private theorem check_00010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00010110 :=
  adaptiveCornerCheck_split box_00010110 true check_000101100 check_000101101

private def box_00010111 : RayRectangle := box_0001011.half false true

private def pw99 := cornerPower qLo qHi (845963/8388608:ℚ) (263536509432,263536509441) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (7137419/8388608:ℚ) (7741354024892,7741354024909) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (7542645/8388608:ℚ) (8449446350444,8449446350456) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (1251189/8388608:ℚ) (490048789311,490048789324) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw21,pw86,![pw99,pw100,pw101,pw102]⟩

private def gap12Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw31.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw31 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap13Cap : ℚ := 4*(pw44.cert.values.hi)

private theorem gap13 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_uniform pw44 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_00010111 : Fin 3 → ℚ := ![(713693/4194304:ℚ), (21295/131072:ℚ), (-1946701/1048576:ℚ)]

private def mixed_00010111 : ℚ := (-234225/131072:ℚ)

private def form_00010111 : CornerBilinear := cornerBilinearOf 0 shift_00010111 mixed_00010111

private theorem check_00010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010111) (cross:=mixed_00010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010111) (ps:=profiles) box_00010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt18 pt8 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw35,pw35,pw32] (by decide +kernel) (gx:=gap12Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private theorem check_0001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001011 :=
  adaptiveCornerCheck_split box_0001011 false check_00010110 check_00010111

private theorem check_000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000101 :=
  adaptiveCornerCheck_split box_000101 true check_0001010 check_0001011

private theorem check_00010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00010 :=
  adaptiveCornerCheck_split box_00010 true check_000100 check_000101

private def box_00011 : RayRectangle := box_0001.half false true

private def pw103 := cornerPower qLo qHi (887681/4194304:ℚ) (853289822830,853289822847) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (2984833/4194304:ℚ) (5832273086304,5832273086329) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (3306623/4194304:ℚ) (6859818819247,6859818819267) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (1209471/4194304:ℚ) (1393214887713,1393214887734) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw3,pw86,![pw103,pw104,pw105,pw106]⟩

private def gap14Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap15Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap15 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw107 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (HlawkaLower.criticalCornerPowers.2.1.2.2.1)

private def pw108 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw109 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.1)

private def shift_00011 : Fin 3 → ℚ := ![(35009/262144:ℚ), (119177/1048576:ℚ), (-5197657/8388608:ℚ)]

private def mixed_00011 : ℚ := (-132281/2097152:ℚ)

private def form_00011 : CornerBilinear := cornerBilinearOf 0 shift_00011 mixed_00011

private theorem check_00011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011) (cross:=mixed_00011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011) (ps:=profiles) box_00011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt19 pt3 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw107,pw35,pw108,pw109] (by decide +kernel) (gx:=gap14Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_0001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001 :=
  adaptiveCornerCheck_split box_0001 false check_00010 check_00011

private theorem check_000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_split box_000 true check_0000 check_0001

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half true false

private def box_00100 : RayRectangle := box_0010.half false false

private def box_001000 : RayRectangle := box_00100.half true false

private def box_0010000 : RayRectangle := box_001000.half true false

private def box_00100000 : RayRectangle := box_0010000.half false false

private def box_001000000 : RayRectangle := box_00100000.half true false

private def box_0010000000 : RayRectangle := box_001000000.half false false

private def box_00100000000 : RayRectangle := box_0010000000.half true false

private def box_001000000000 : RayRectangle := box_00100000000.half false false

private theorem check_001000000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000000000 :=
  adaptiveCornerCheck_omitted (r:=box_001000000000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(13717421123,13717421127),
    (0,0),
    (1316872427980,1316872428031)⟩,⟨(0,0),
    (1316872427980,1316872428031),
    (1316872427980,1316872428031)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001000000001 : RayRectangle := box_00100000000.half false true

private def box_0010000000010 : RayRectangle := box_001000000001.half true false

private def pw110 := cornerPower qLo qHi (735431/33554432:ℚ) (23454036878,23454036882) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (32716999/33554432:ℚ) (9607331332360,9607331332366) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (33343289/33554432:ℚ) (9900449131339,9900449131342) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (313145/33554432:ℚ) (6060649016,6060649019) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw81,pw78,![pw110,pw111,pw112,pw113]⟩

private def pw114 := cornerPower qLo qHi (279951/8388608:ℚ) (45670092002,45670092007) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (8013199/8388608:ℚ) (9300036431291,9300036431298) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (8239729/8388608:ℚ) (9720168442364,9720168442368) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (244337/8388608:ℚ) (36810527142,36810527146) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw69,pw78,![pw114,pw115,pw116,pw117]⟩

private def pw118 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.1)

private def gap16Cap : ℚ := 4*(pw118.cert.values.hi)

private theorem gap16 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_uniform pw118 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0010000000010 : Fin 3 → ℚ := ![(99611/524288:ℚ), (98029/524288:ℚ), (600407/131072:ℚ)]

private def mixed_0010000000010 : ℚ := (20943/4096:ℚ)

private def form_0010000000010 : CornerBilinear := cornerBilinearOf 0 shift_0010000000010 mixed_0010000000010

private theorem check_0010000000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010000000010) (cross:=mixed_0010000000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010000000010) (ps:=profiles) box_0010000000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt21 pt17 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw64,pw64,pw62] (by decide +kernel) (gx:=gap8Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_0010000000011 : RayRectangle := box_001000000001.half true true

private def pw119 := cornerPower qLo qHi (279723/8388608:ℚ) (45611153346,45611153351) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (8144043/8388608:ℚ) (9541869704835,9541869704841) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (8371029/8388608:ℚ) (9966806204683,9966806204686) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (17579/8388608:ℚ) (568025339,568025342) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw81,pw61,![pw119,pw120,pw121,pw122]⟩

private def pw123 := cornerPower qLo qHi (1518651/33554432:ℚ) (74019769917,74019769923) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (31927355/33554432:ℚ) (9242415594512,9242415594520) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (33084357/33554432:ℚ) (9778869009156,9778869009160) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (578501/33554432:ℚ) (16032622630,16032622634) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw69,pw61,![pw123,pw124,pw125,pw126]⟩

private def pw127 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.1)

private def gap17Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (1/32:ℚ) pw127.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw127 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010000000011 : Fin 3 → ℚ := ![(4986649/16777216:ℚ), (155301/524288:ℚ), (-598283/262144:ℚ)]

private def mixed_0010000000011 : ℚ := (-7693/4096:ℚ)

private def form_0010000000011 : CornerBilinear := cornerBilinearOf 0 shift_0010000000011 mixed_0010000000011

private theorem check_0010000000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010000000011) (cross:=mixed_0010000000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010000000011) (ps:=profiles) box_0010000000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt23 pt22 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw64,pw64,pw79] (by decide +kernel) (gx:=gap8Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private theorem check_001000000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000000001 :=
  adaptiveCornerCheck_split box_001000000001 true check_0010000000010 check_0010000000011

private theorem check_00100000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000000 :=
  adaptiveCornerCheck_split box_00100000000 false check_001000000000 check_001000000001

private def box_00100000001 : RayRectangle := box_0010000000.half true true

private def box_001000000010 : RayRectangle := box_00100000001.half false false

private theorem check_001000000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000000010 :=
  adaptiveCornerCheck_omitted (r:=box_001000000010) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(41152263373,41152263377),
    (0,0),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001000000011 : RayRectangle := box_00100000001.half false true

private def box_0010000000110 : RayRectangle := box_001000000011.half false false

private theorem check_0010000000110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000000110 :=
  adaptiveCornerCheck_omitted (r:=box_0010000000110) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9387986332496,9387986332503),
    (9815995952123,9815995952130),
    (9723070854223,9723070854231)⟩,⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(4572473707,4572473710),
    (877914951986,877914952028),
    (1316872427980,1316872428031)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010000000111 : RayRectangle := box_001000000011.half false true

private theorem check_0010000000111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000000111 :=
  adaptiveCornerCheck_omitted (r:=box_0010000000111) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9147194757498,9147194757506),
    (9723070854223,9723070854231),
    (9629511313651,9629511313660)⟩,⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(4572473707,4572473710),
    (1316872427980,1316872428031),
    (877914951986,877914952028)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001000000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000000011 :=
  adaptiveCornerCheck_split box_001000000011 false check_0010000000110 check_0010000000111

private theorem check_00100000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000001 :=
  adaptiveCornerCheck_split box_00100000001 false check_001000000010 check_001000000011

private theorem check_0010000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000000 :=
  adaptiveCornerCheck_split box_0010000000 true check_00100000000 check_00100000001

private def box_0010000001 : RayRectangle := box_001000000.half false true

private def box_00100000010 : RayRectangle := box_0010000001.half true false

private def pw128 := cornerPower qLo qHi (38099/524288:ℚ) (156773407699,156773407706) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (480467/524288:ℚ) (8708028694765,8708028694777) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (502573/524288:ℚ) (9351537657469,9351537657477) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (27437/524288:ℚ) (93173685361,93173685367) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw52,pw61,![pw128,pw129,pw130,pw131]⟩

private def gap18Cap : ℚ := 4*(pw78.cert.values.hi)

private theorem gap18 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_uniform pw78 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_00100000010 : Fin 3 → ℚ := ![(224527/1048576:ℚ), (111525/524288:ℚ), (-802427/262144:ℚ)]

private def mixed_00100000010 : ℚ := (-94159/32768:ℚ)

private def form_00100000010 : CornerBilinear := cornerBilinearOf 0 shift_00100000010 mixed_00100000010

private theorem check_00100000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100000010) (cross:=mixed_00100000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100000010) (ps:=profiles) box_00100000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt24 pt18 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw63,pw35,pw64,pw63] (by decide +kernel) (gx:=gap10Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_00100000011 : RayRectangle := box_0010000001.half true true

private def pw132 := cornerPower qLo qHi (2344907/33554432:ℚ) (147359747769,147359747776) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (31705035/33554432:ℚ) (9140618866459,9140618866467) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (33306677/33554432:ℚ) (9883224521776,9883224521780) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (247755/33554432:ℚ) (4181113028,4181113032) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw69,pw44,![pw132,pw133,pw134,pw135]⟩

private def pw136 := cornerPower qLo qHi (3266517/33554432:ℚ) (249200529664,249200529673) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (30529493/33554432:ℚ) (8609313328228,8609313328239) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (32385067/33554432:ℚ) (9453301455849,9453301455856) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (927787/33554432:ℚ) (33896150984,33896150988) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw52,pw44,![pw136,pw137,pw138,pw139]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw79.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw79 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00100000011 : Fin 3 → ℚ := ![(2318421/16777216:ℚ), (511/4096:ℚ), (-330843/524288:ℚ)]

private def mixed_00100000011 : ℚ := (-1925/32768:ℚ)

private def form_00100000011 : CornerBilinear := cornerBilinearOf 0 shift_00100000011 mixed_00100000011

private theorem check_00100000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100000011) (cross:=mixed_00100000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100000011) (ps:=profiles) box_00100000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt26 pt25 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw35,pw64,pw62] (by decide +kernel) (gx:=gap10Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private theorem check_0010000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000001 :=
  adaptiveCornerCheck_split box_0010000001 true check_00100000010 check_00100000011

private theorem check_001000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000000 :=
  adaptiveCornerCheck_split box_001000000 false check_0010000000 check_0010000001

private def box_001000001 : RayRectangle := box_00100000.half true true

private def box_0010000010 : RayRectangle := box_001000001.half false false

private def box_00100000100 : RayRectangle := box_0010000010.half false false

private theorem check_00100000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000100 :=
  adaptiveCornerCheck_omitted (r:=box_00100000100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(175838397709,175838397717),
    (1316872427980,1316872428031),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00100000101 : RayRectangle := box_0010000010.half false true

private theorem check_00100000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000101 :=
  adaptiveCornerCheck_omitted (r:=box_00100000101) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(78251337374,78251337380),
    (0,0),
    (2504042796019,2504042796085)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000010 :=
  adaptiveCornerCheck_split box_0010000010 false check_00100000100 check_00100000101

private def box_0010000011 : RayRectangle := box_001000001.half false true

private def box_00100000110 : RayRectangle := box_0010000011.half false false

private def box_001000001100 : RayRectangle := box_00100000110.half true false

private theorem check_001000001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000001100 :=
  adaptiveCornerCheck_omitted (r:=box_001000001100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8790356821163,8790356821174),
    (9629511313651,9629511313660),
    (9440428223900,9440428223913)⟩,⟨(175838397709,175838397717),
    (1975308641971,1975308642033),
    (2504042796019,2504042796085)⟩,⟨(0,0),
    (1316872427980,1316872428031),
    (1316872427980,1316872428031)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001000001101 : RayRectangle := box_00100000110.half true true

private theorem check_001000001101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000001101 :=
  adaptiveCornerCheck_omitted (r:=box_001000001101) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8790356821163,8790356821174),
    (9629511313651,9629511313660),
    (9440428223900,9440428223913)⟩,⟨(299723761657,299723761667),
    (2504042796019,2504042796085),
    (2962962962958,2962962963027)⟩,⟨(41152263373,41152263377),
    (0,0),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100000110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000110 :=
  adaptiveCornerCheck_split box_00100000110 true check_001000001100 check_001000001101

private def box_00100000111 : RayRectangle := box_0010000011.half false true

private def pw140 := cornerPower qLo qHi (29/32:ℚ) (8555388077909,8555388077921) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (1385843/16777216:ℚ) (192077422126,192077422134) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (15541619/16777216:ℚ) (8858124498856,8858124498866) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (16439949/16777216:ℚ) (9683258688051,9683258688056) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (187021/16777216:ℚ) (8032272591,8032272594) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw140,pw44,![pw141,pw142,pw143,pw144]⟩

private def pw145 := cornerPower qLo qHi (281947/2097152:ℚ) (415685356809,415685356821) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (1920347/2097152:ℚ) (8697108158874,8697108158885) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (2077349/2097152:ℚ) (9850748954997,9850748955001) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (85339/2097152:ℚ) (62537080459,62537080464) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw140,pw30,![pw145,pw146,pw147,pw148]⟩

private def pw149 := cornerPower qLo qHi (4960433/33554432:ℚ) (483187957587,483187957600) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (30126257/33554432:ℚ) (8429780802667,8429780802680) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (32788303/33554432:ℚ) (9640539036996,9640539037001) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (766129/33554432:ℚ) (25024562258,25024562262) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw52,pw30,![pw149,pw150,pw151,pw152]⟩

private def gap20Cap : ℚ := cornerBlendUpper qHi (-29/32:ℚ) (-7/8:ℚ) pw15.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((-29/32:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw15 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap21Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw62.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw62 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw153 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (HlawkaLower.criticalCornerPowers.2.2.1.2.1)

private def shift_00100000111 : Fin 3 → ℚ := ![(73947/16777216:ℚ), (-16093/524288:ℚ), (157515/262144:ℚ)]

private def mixed_00100000111 : ℚ := (22775/16384:ℚ)

private def form_00100000111 : CornerBilinear := cornerBilinearOf 0 shift_00100000111 mixed_00100000111

private theorem check_00100000111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100000111) (cross:=mixed_00100000111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100000111) (ps:=profiles) box_00100000111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt29 pt27 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw153,pw17,pw64,pw62] (by decide +kernel) (gx:=gap20Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_0010000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000011 :=
  adaptiveCornerCheck_split box_0010000011 false check_00100000110 check_00100000111

private theorem check_001000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000001 :=
  adaptiveCornerCheck_split box_001000001 false check_0010000010 check_0010000011

private theorem check_00100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000 :=
  adaptiveCornerCheck_split box_00100000 true check_001000000 check_001000001

private def box_00100001 : RayRectangle := box_0010000.half false true

private def box_001000010 : RayRectangle := box_00100001.half true false

private def pw154 := cornerPower qLo qHi (2558085/16777216:ℚ) (507451830847,507451830860) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (14092421/16777216:ℚ) (7585146881611,7585146881628) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (15267707/16777216:ℚ) (8611959923963,8611959923974) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (1636219/16777216:ℚ) (249916851546,249916851556) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw21,pw44,![pw154,pw155,pw156,pw157]⟩

private def gap22Cap : ℚ := 4*(pw61.cert.values.hi)

private theorem gap22 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_uniform pw61 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_001000010 : Fin 3 → ℚ := ![(713693/4194304:ℚ), (21295/131072:ℚ), (-310767/262144:ℚ)]

private def mixed_001000010 : ℚ := (-93221/131072:ℚ)

private def form_001000010 : CornerBilinear := cornerBilinearOf 0 shift_001000010 mixed_001000010

private theorem check_001000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000010) (cross:=mixed_001000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000010) (ps:=profiles) box_001000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt27 pt19 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw153,pw17,pw35,pw153] (by decide +kernel) (gx:=gap12Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private def box_001000011 : RayRectangle := box_00100001.half true true

private def pw158 := cornerPower qLo qHi (6875347/33554432:ℚ) (810632878289,810632878306) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (27846867/33554432:ℚ) (7441490952792,7441490952810) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (30873389/33554432:ℚ) (8763526442700,8763526442711) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (1513261/33554432:ℚ) (73603815040,73603815046) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw21,pw30,![pw158,pw159,pw160,pw161]⟩

private def shift_001000011 : Fin 3 → ℚ := ![(2713871/16777216:ℚ), (39095/262144:ℚ), (-1102167/1048576:ℚ)]

private def mixed_001000011 : ℚ := (-65261/131072:ℚ)

private def form_001000011 : CornerBilinear := cornerBilinearOf 0 shift_001000011 mixed_001000011

private theorem check_001000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000011) (cross:=mixed_001000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000011) (ps:=profiles) box_001000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt30 pt31 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw46,pw17,pw64,pw45] (by decide +kernel) (gx:=gap12Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_00100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100001 :=
  adaptiveCornerCheck_split box_00100001 true check_001000010 check_001000011

private theorem check_0010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000 :=
  adaptiveCornerCheck_split box_0010000 false check_00100000 check_00100001

private def box_0010001 : RayRectangle := box_001000.half true true

private def box_00100010 : RayRectangle := box_0010001.half false false

private def box_001000100 : RayRectangle := box_00100010.half false false

private def box_0010001000 : RayRectangle := box_001000100.half true false

private theorem check_0010001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001000 :=
  adaptiveCornerCheck_omitted (r:=box_0010001000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(527515193131,527515193144),
    (2962962962958,2962962963027),
    (3756064194031,3756064194101)⟩,⟨(370370370368,370370370380),
    (1975308641971,1975308642033),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010001001 : RayRectangle := box_001000100.half true true

private theorem check_0010001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001001 :=
  adaptiveCornerCheck_omitted (r:=box_0010001001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(899171284973,899171284991),
    (3756064194031,3756064194101),
    (4444444444440,4444444444509)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000100 :=
  adaptiveCornerCheck_split box_001000100 true check_0010001000 check_0010001001

private def box_001000101 : RayRectangle := box_00100010.half false true

private def box_0010001010 : RayRectangle := box_001000101.half true false

private theorem check_0010001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001010 :=
  adaptiveCornerCheck_omitted (r:=box_0010001010) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(527515193131,527515193144),
    (2962962962958,2962962963027),
    (3756064194031,3756064194101)⟩,⟨(123456790122,123456790128),
    (0,0),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010001011 : RayRectangle := box_001000101.half true true

private theorem check_0010001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001011 :=
  adaptiveCornerCheck_omitted (r:=box_0010001011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(899171284973,899171284991),
    (3756064194031,3756064194101),
    (4444444444440,4444444444509)⟩,⟨(370370370368,370370370380),
    (1975308641971,1975308642033),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000101 :=
  adaptiveCornerCheck_split box_001000101 true check_0010001010 check_0010001011

private theorem check_00100010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100010 :=
  adaptiveCornerCheck_split box_00100010 false check_001000100 check_001000101

private def box_00100011 : RayRectangle := box_0010001.half false true

private def box_001000110 : RayRectangle := box_00100011.half false false

private def box_0010001100 : RayRectangle := box_001000110.half true false

private def pw162 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw163 := cornerPower qLo qHi (6757439/33554432:ℚ) (788709737033,788709737049) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (29826111/33554432:ℚ) (8297055558900,8297055558914) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (33088449/33554432:ℚ) (9780786071589,9780786071594) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (2563135/33554432:ℚ) (169680175663,169680175671) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw52,pw162,![pw163,pw164,pw165,pw166]⟩

private def pw167 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw168 := cornerPower qLo qHi (5869595/33554432:ℚ) (630897359603,630897359617) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (28938267/33554432:ℚ) (7909021849971,7909021849987) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (31879141/33554432:ℚ) (9220303860317,9220303860325) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (421861/33554432:ℚ) (9719661850,9719661853) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw167,pw30,![pw168,pw169,pw170,pw171]⟩

private def pw172 := cornerPower qLo qHi (1921359/8388608:ℚ) (967152621487,967152621505) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (7164239/8388608:ℚ) (7787510251939,7787510251955) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (8040113/8388608:ℚ) (9349593109431,9349593109438) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (348495/8388608:ℚ) (64622662480,64622662485) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw167,pw162,![pw172,pw173,pw174,pw175]⟩

private def pw176 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def gap23Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-13/16:ℚ) pw176.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw176 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap24Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (3/16:ℚ) pw45.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010001100 : Fin 3 → ℚ := ![(3209907/16777216:ℚ), (44271/262144:ℚ), (-126515/131072:ℚ)]

private def mixed_0010001100 : ℚ := (-18835/65536:ℚ)

private def form_0010001100 : CornerBilinear := cornerBilinearOf 0 shift_0010001100 mixed_0010001100

private theorem check_0010001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010001100) (cross:=mixed_0010001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010001100) (ps:=profiles) box_0010001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt33 pt34 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw32,pw108,pw64,pw63] (by decide +kernel) (gx:=gap23Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_0010001101 : RayRectangle := box_001000110.half true true

private theorem check_0010001101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001101 :=
  adaptiveCornerCheck_omitted (r:=box_0010001101) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(899171284973,899171284991),
    (3756064194031,3756064194101),
    (4444444444440,4444444444509)⟩,⟨(123456790122,123456790128),
    (0,0),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001000110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000110 :=
  adaptiveCornerCheck_split box_001000110 true check_0010001100 check_0010001101

private def box_001000111 : RayRectangle := box_00100011.half false true

private def pw177 := cornerPower qLo qHi (9524761/33554432:ℚ) (1358909885093,1358909885114) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (28399129/33554432:ℚ) (7676753503652,7676753503668) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (32418279/33554432:ℚ) (9468671777524,9468671777531) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (3233305/33554432:ℚ) (245196633444,245196633453) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw167,pw13,![pw177,pw178,pw179,pw180]⟩

private def pw181 := cornerPower qLo qHi (10475603/33554432:ℚ) (1580116634381,1580116634404) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (27252819/33554432:ℚ) (7191457677555,7191457677574) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (31467437/33554432:ℚ) (9032287259044,9032287259053) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (2086995/33554432:ℚ) (122510436466,122510436472) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw21,pw13,![pw181,pw182,pw183,pw184]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-3/4:ℚ) pw31.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw31 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap26Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw45.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001000111 : Fin 3 → ℚ := ![(774181/16777216:ℚ), (-6043/524288:ℚ), (-105523/262144:ℚ)]

private def mixed_001000111 : ℚ := (27455/65536:ℚ)

private def form_001000111 : CornerBilinear := cornerBilinearOf 0 shift_001000111 mixed_001000111

private theorem check_001000111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000111) (cross:=mixed_001000111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000111) (ps:=profiles) box_001000111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt36 pt32 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw107,pw15,pw35,pw45] (by decide +kernel) (gx:=gap25Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private theorem check_00100011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100011 :=
  adaptiveCornerCheck_split box_00100011 false check_001000110 check_001000111

private theorem check_0010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001 :=
  adaptiveCornerCheck_split box_0010001 false check_00100010 check_00100011

private theorem check_001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000 :=
  adaptiveCornerCheck_split box_001000 true check_0010000 check_0010001

private def box_001001 : RayRectangle := box_00100.half true true

private def box_0010010 : RayRectangle := box_001001.half false false

private def box_00100100 : RayRectangle := box_0010010.half false false

private def box_001001000 : RayRectangle := box_00100100.half true false

private def box_0010010000 : RayRectangle := box_001001000.half false false

private def pw185 := cornerPower qLo qHi (7755743/33554432:ℚ) (981213195941,981213195960) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (32921567/33554432:ℚ) (9702716054650,9702716054655) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (34187297/33554432:ℚ) (10300582145080,10300582145085) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw185,pw186,pw187,pw185]⟩

private def pw188 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.1)

private def pw189 := cornerPower qLo qHi (5717361/16777216:ℚ) (1815480323627,1815480323651) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (16203121/16777216:ℚ) (9463100058723,9463100058730) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (17351311/16777216:ℚ) (10547756686585,10547756686592) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw0,pw188,![pw189,pw190,pw191,pw189]⟩

private def pw192 := cornerPower qLo qHi (8204351/33554432:ℚ) (1072678233945,1072678233964) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (32321599/33554432:ℚ) (9423954474612,9423954474618) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (33738689/33554432:ℚ) (10087174512597,10087174512601) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (7155775/33554432:ℚ) (863659231791,863659231808) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw81,pw13,![pw192,pw193,pw194,pw195]⟩

private def pw196 := cornerPower qLo qHi (11894995/33554432:ℚ) (1932660938493,1932660938518) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (31817939/33554432:ℚ) (9192263781153,9192263781162) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (34242349/33554432:ℚ) (10326884434356,10326884434361) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (10846419/33554432:ℚ) (1669681833272,1669681833295) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw81,pw188,![pw196,pw197,pw198,pw199]⟩

private def gap27Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-31/32:ℚ) pw35.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-31/32:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw35 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap28Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw32.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw200 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0010010000 : Fin 3 → ℚ := ![(2770535/16777216:ℚ), (49505/262144:ℚ), (-1955107/2097152:ℚ)]

private def mixed_0010010000 : ℚ := (-11665/65536:ℚ)

private def form_0010010000 : CornerBilinear := cornerBilinearOf 0 shift_0010010000 mixed_0010010000

private theorem check_0010010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010010000) (cross:=mixed_0010010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010010000) (ps:=profiles) box_0010010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt39 pt40 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw200,pw64,pw47,pw48] (by decide +kernel) (gx:=gap27Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private def box_0010010001 : RayRectangle := box_001001000.half false true

private theorem check_0010010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010010001 :=
  adaptiveCornerCheck_omitted (r:=box_0010010001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(1582545579396,1582545579418),
    (4444444444440,4444444444509),
    (5634096291049,5634096291111)⟩,⟨(1223172958066,1223172958086),
    (3756064194031,3756064194101),
    (5354505562457,5354505562521)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001000 :=
  adaptiveCornerCheck_split box_001001000 false check_0010010000 check_0010010001

private def box_001001001 : RayRectangle := box_00100100.half true true

private def pw201 := cornerPower qLo qHi (7586343/16777216:ℚ) (2842388010212,2842388010239) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (15974951/16777216:ℚ) (9252762726608,9252762726616) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (17579481/16777216:ℚ) (10768439991893,10768439991901) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw201,pw202,pw203,pw201]⟩

private def pw204 := cornerPower qLo qHi (6178465/16777216:ℚ) (2052962280392,2052962280417) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (15615649/16777216:ℚ) (8925093912691,8925093912701) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (16890207/16777216:ℚ) (10106953939485,10106953939489) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (5129889/16777216:ℚ) (1528830688437,1528830688460) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw69,pw188,![pw204,pw205,pw206,pw207]⟩

private def pw208 := cornerPower qLo qHi (8055759/16777216:ℚ) (3126148901325,3126148901353) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (15395791/16777216:ℚ) (8726750211556,8726750211567) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (17110065/16777216:ℚ) (10316265844881,10316265844886) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (7007183/16777216:ℚ) (2506222169909,2506222169935) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw69,pw3,![pw208,pw209,pw210,pw211]⟩

private def gap29Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw200.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw200 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw212 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.1)

private def shift_001001001 : Fin 3 → ℚ := ![(1299505/8388608:ℚ), (11015/65536:ℚ), (-476699/524288:ℚ)]

private def mixed_001001001 : ℚ := (-1039/8192:ℚ)

private def form_001001001 : CornerBilinear := cornerBilinearOf 0 shift_001001001 mixed_001001001

private theorem check_001001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001001001) (cross:=mixed_001001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001001001) (ps:=profiles) box_001001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt42 pt43 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw14,pw35,pw47,pw212] (by decide +kernel) (gx:=gap6Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private theorem check_00100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100100 :=
  adaptiveCornerCheck_split box_00100100 true check_001001000 check_001001001

private def box_00100101 : RayRectangle := box_0010010.half false true

private def box_001001010 : RayRectangle := box_00100101.half true false

private theorem check_001001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001010 :=
  adaptiveCornerCheck_omitted (r:=box_001001010) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(1582545579396,1582545579418),
    (4444444444440,4444444444509),
    (5634096291049,5634096291111)⟩,⟨(899171284973,899171284991),
    (2962962962958,2962962963027),
    (5064145854069,5064145854135)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001001011 : RayRectangle := box_00100101.half true true

private theorem check_001001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001011 :=
  adaptiveCornerCheck_omitted (r:=box_001001011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(1840611287094,1840611287117),
    (4444444444440,4444444444509),
    (6165745954114,6165745954171)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100101 :=
  adaptiveCornerCheck_split box_00100101 true check_001001010 check_001001011

private theorem check_0010010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010010 :=
  adaptiveCornerCheck_split box_0010010 false check_00100100 check_00100101

private def box_0010011 : RayRectangle := box_001001.half false true

private def box_00100110 : RayRectangle := box_0010011.half false false

private def box_001001100 : RayRectangle := box_00100110.half true false

private theorem check_001001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001100 :=
  adaptiveCornerCheck_omitted (r:=box_001001100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(1582545579396,1582545579418),
    (4444444444440,4444444444509),
    (5634096291049,5634096291111)⟩,⟨(527515193131,527515193144),
    (1975308641971,1975308642033),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001001101 : RayRectangle := box_00100110.half true true

private theorem check_001001101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001101 :=
  adaptiveCornerCheck_omitted (r:=box_001001101) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(1339159542896,1339159542917),
    (3756064194031,3756064194101),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100110 :=
  adaptiveCornerCheck_split box_00100110 true check_001001100 check_001001101

private def box_00100111 : RayRectangle := box_0010011.half false true

private def box_001001110 : RayRectangle := box_00100111.half true false

private theorem check_001001110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001110 :=
  adaptiveCornerCheck_omitted (r:=box_001001110) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6762016379352,6762016379372),
    (8856253776909,8856253776931),
    (8451144436577,8451144436606)⟩,⟨(1582545579396,1582545579418),
    (4444444444440,4444444444509),
    (5634096291049,5634096291111)⟩,⟨(234754012125,234754012134),
    (0,0),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001001111 : RayRectangle := box_00100111.half true true

private theorem check_001001111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001111 :=
  adaptiveCornerCheck_omitted (r:=box_001001111) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6762016379352,6762016379372),
    (8856253776909,8856253776931),
    (8451144436577,8451144436606)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(899171284973,899171284991),
    (2962962962958,2962962963027),
    (5064145854069,5064145854135)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100111 :=
  adaptiveCornerCheck_split box_00100111 true check_001001110 check_001001111

private theorem check_0010011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010011 :=
  adaptiveCornerCheck_split box_0010011 false check_00100110 check_00100111

private theorem check_001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001 :=
  adaptiveCornerCheck_split box_001001 false check_0010010 check_0010011

private theorem check_00100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100 :=
  adaptiveCornerCheck_split box_00100 true check_001000 check_001001

private def box_00101 : RayRectangle := box_0010.half false true

private def box_001010 : RayRectangle := box_00101.half true false

private def pw213 := cornerPower qLo qHi (451885/1048576:ℚ) (2633795843873,2633795843900) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (714029/1048576:ℚ) (5438698940058,5438698940084) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (858835/1048576:ℚ) (7287848199896,7287848199914) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (72403/1048576:ℚ) (144579533173,144579533180) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw213,pw214,pw215,pw216]⟩

private def gap30Cap : ℚ := 4*(pw30.cert.values.hi)

private theorem gap30 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_uniform pw30 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_001010 : Fin 3 → ℚ := ![(35009/262144:ℚ), (119177/1048576:ℚ), (-1849405/2097152:ℚ)]

private def mixed_001010 : ℚ := (-267121/1048576:ℚ)

private def form_001010 : CornerBilinear := cornerBilinearOf 0 shift_001010 mixed_001010

private theorem check_001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001010) (cross:=mixed_001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001010) (ps:=profiles) box_001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt37 pt20 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw33,pw15,pw35,pw107] (by decide +kernel) (gx:=gap14Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private def box_001011 : RayRectangle := box_00101.half true true

private def pw217 := cornerPower qLo qHi (18015143/33554432:ℚ) (3731490387550,3731490387578) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (26403751/33554432:ℚ) (6839594368613,6839594368633) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (32316505/33554432:ℚ) (9421600519084,9421600519091) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (9626535/33554432:ℚ) (1381995718829,1381995718850) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw21,pw3,![pw217,pw218,pw219,pw220]⟩

private def pw221 := cornerPower qLo qHi (22015319/33554432:ℚ) (5127579265971,5127579265997) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (28316329/33554432:ℚ) (7641308808126,7641308808143) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (5238103/33554432:ℚ) (526753599117,526753599130) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw221,pw221,pw222,pw223]⟩

private def gap31Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw32.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw224 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (HlawkaLower.criticalCornerPowers.2.2.1.1)

private def shift_001011 : Fin 3 → ℚ := ![(1933379/16777216:ℚ), (112523/2097152:ℚ), (-3391613/4194304:ℚ)]

private def mixed_001011 : ℚ := (-15459/1048576:ℚ)

private def form_001011 : CornerBilinear := cornerBilinearOf 0 shift_001011 mixed_001011

private theorem check_001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001011) (cross:=mixed_001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001011) (ps:=profiles) box_001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt46 pt45 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw224,pw176,pw35,pw107] (by decide +kernel) (gx:=gap14Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private theorem check_00101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101 :=
  adaptiveCornerCheck_split box_00101 true check_001010 check_001011

private theorem check_0010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_split box_0010 false check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private def box_001100 : RayRectangle := box_00110.half false false

private def box_0011000 : RayRectangle := box_001100.half true false

private def box_00110000 : RayRectangle := box_0011000.half false false

private def pw225 := cornerPower qLo qHi (22760427/33554432:ℚ) (5405348327382,5405348327408) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (31149035/33554432:ℚ) (8887862332702,8887862332712) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (35959829/33554432:ℚ) (11159795043998,11159795044010) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw0,pw21,![pw225,pw226,pw227,pw225]⟩

private def pw228 := cornerPower qLo qHi (23723527/33554432:ℚ) (5772330507531,5772330507556) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (30014983/33554432:ℚ) (8380484524426,8380484524439) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (34996729/33554432:ℚ) (10689791925748,10689791925755) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (21626375/33554432:ℚ) (4984743163876,4984743163902) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw69,pw21,![pw228,pw229,pw230,pw231]⟩

private def gap32Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw14.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw232 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.1)

private def shift_00110000 : Fin 3 → ℚ := ![(633819/4194304:ℚ), (19785/131072:ℚ), (-3781725/4194304:ℚ)]

private def mixed_00110000 : ℚ := (-6067/65536:ℚ)

private def form_00110000 : CornerBilinear := cornerBilinearOf 0 shift_00110000 mixed_00110000

private theorem check_00110000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110000) (cross:=mixed_00110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110000) (ps:=profiles) box_00110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt48 pt44 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw232,pw35,pw34,pw109] (by decide +kernel) (gx:=gap6Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private def box_00110001 : RayRectangle := box_0011000.half false true

private theorem check_00110001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110001 :=
  adaptiveCornerCheck_omitted (r:=box_00110001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(4747636738191,4747636738218),
    (6666666666663,6666666666715),
    (8451144436577,8451144436606)⟩,⟨(3669518874201,3669518874229),
    (5634096291049,5634096291111),
    (8031758343689,8031758343724)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0011000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011000 :=
  adaptiveCornerCheck_split box_0011000 false check_00110000 check_00110001

private def box_0011001 : RayRectangle := box_001100.half true true

private def pw233 := cornerPower qLo qHi (30445971/33554432:ℚ) (8572012281354,8572012281365) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (36662893/33554432:ℚ) (11507589151304,11507589151318) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw233,pw233,pw234,pw233]⟩

private def pw235 := cornerPower qLo qHi (24691179/33554432:ℚ) (6149930590770,6149930590793) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (28885483/33554432:ℚ) (7886169033452,7886169033468) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (34029077/33554432:ℚ) (10225127021611,10225127021615) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (20496875/33554432:ℚ) (4578459515456,4578459515483) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw52,pw21,![pw235,pw236,pw237,pw238]⟩

private def pw239 := cornerPower qLo qHi (4056661/4194304:ℚ) (9484883715593,9484883715599) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (3532373/4194304:ℚ) (7616796288166,7616796288183) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (4331947/4194304:ℚ) (10525101521102,10525101521108) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw52,pw0,![pw239,pw240,pw241,pw240]⟩

private def gap33Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw31.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw31 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0011001 : Fin 3 → ℚ := ![(3464965/16777216:ℚ), (396095/2097152:ℚ), (-256485/262144:ℚ)]

private def mixed_0011001 : ℚ := (-76565/524288:ℚ)

private def form_0011001 : CornerBilinear := cornerBilinearOf 0 shift_0011001 mixed_0011001

private theorem check_0011001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011001) (cross:=mixed_0011001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011001) (ps:=profiles) box_0011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt50 pt51 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw35,pw17,pw34,pw17] (by decide +kernel) (gx:=gap4Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private theorem check_001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100 :=
  adaptiveCornerCheck_split box_001100 true check_0011000 check_0011001

private def box_001101 : RayRectangle := box_00110.half false true

private def box_0011010 : RayRectangle := box_001101.half true false

private theorem check_0011010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011010 :=
  adaptiveCornerCheck_omitted (r:=box_0011010) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(4747636738191,4747636738218),
    (6666666666663,6666666666715),
    (8451144436577,8451144436606)⟩,⟨(2697513854924,2697513854951),
    (4444444444440,4444444444509),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0011011 : RayRectangle := box_001101.half true true

private theorem check_0011011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011011 :=
  adaptiveCornerCheck_omitted (r:=box_0011011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (6666666666663,6666666666715),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001101 :=
  adaptiveCornerCheck_split box_001101 true check_0011010 check_0011011

private theorem check_00110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_split box_00110 false check_001100 check_001101

private def box_00111 : RayRectangle := box_0011.half false true

private def box_001110 : RayRectangle := box_00111.half false false

private def box_0011100 : RayRectangle := box_001110.half true false

private theorem check_0011100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011100 :=
  adaptiveCornerCheck_omitted (r:=box_0011100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(4747636738191,4747636738218),
    (6666666666663,6666666666715),
    (8451144436577,8451144436606)⟩,⟨(1582545579396,1582545579418),
    (2962962962958,2962962963027),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0011101 : RayRectangle := box_001110.half true true

private theorem check_0011101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011101 :=
  adaptiveCornerCheck_omitted (r:=box_0011101) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(4017478628693,4017478628721),
    (5634096291049,5634096291111),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001110 :=
  adaptiveCornerCheck_split box_001110 true check_0011100 check_0011101

private def box_001111 : RayRectangle := box_00111.half false true

private def pw242 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw243 := cornerPower qLo qHi (10001961/16777216:ℚ) (4405166847168,4405166847195) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (12099113/16777216:ℚ) (5956465602395,5956465602418) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (15163863/16777216:ℚ) (8519306184136,8519306184148) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (3710505/16777216:ℚ) (914944764250,914944764268) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw242,pw3,![pw243,pw244,pw245,pw246]⟩

private def pw247 := cornerPower qLo qHi (35501081/33554432:ℚ) (10934990337434,10934990337443) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (22918169/33554432:ℚ) (5464844389372,5464844389397) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (31607783/33554432:ℚ) (9096219688852,9096219688861) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw242,pw0,![pw247,pw248,pw249,pw248]⟩

private def pw250 := cornerPower qLo qHi (18793569/16777216:ℚ) (11970762049948,11970762049966) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (10404961/16777216:ℚ) (4689784308244,4689784308271) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (14760863/16777216:ℚ) (8163251429828,8163251429842) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw250,pw251,pw252,pw251]⟩

private def gap34Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap35Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw253 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.1)

private def shift_001111 : Fin 3 → ℚ := ![(161673/1048576:ℚ), (160415/2097152:ℚ), (-7481851/8388608:ℚ)]

private def mixed_001111 : ℚ := (-18665/262144:ℚ)

private def form_001111 : CornerBilinear := cornerBilinearOf 0 shift_001111 mixed_001111

private theorem check_001111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111) (cross:=mixed_001111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111) (ps:=profiles) box_001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt53 pt54 pt47 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw253,pw31,pw35,pw109] (by decide +kernel) (gx:=gap34Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private theorem check_00111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111 :=
  adaptiveCornerCheck_split box_00111 false check_001110 check_001111

private theorem check_0011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011 :=
  adaptiveCornerCheck_split box_0011 false check_00110 check_00111

private theorem check_001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001 :=
  adaptiveCornerCheck_split box_001 true check_0010 check_0011

private theorem check_00 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_split box_00 true check_000 check_001

private def box_01 : RayRectangle := box_0.half false true

private def box_010 : RayRectangle := box_01.half true false

private def pw254 := cornerPower qLo qHi (13971447/33554432:ℚ) (2494067998675,2494067998701) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (19582985/33554432:ℚ) (4259152932289,4259152932317) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (47525879/33554432:ℚ) (17362611712567,17362611712634) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw86,pw0,![pw254,pw255,pw254,pw256]⟩

private def pw257 := cornerPower qLo qHi (1872753/4194304:ℚ) (2785985023446,2785985023472) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (2321551/4194304:ℚ) (3916085602768,3916085602796) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw86,pw86,![pw257,pw257,pw258,pw258]⟩

private def gap36Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap36 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw259 := cornerPower (2-qHi) (2-qLo) (16/23:ℚ) (8601750288023,8601750288059) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.1)

private def shift_010 : Fin 3 → ℚ := ![(224399/2097152:ℚ), (3969/65536:ℚ), (-12176255/16777216:ℚ)]

private def mixed_010 : ℚ := (-651873/8388608:ℚ)

private def form_010 : CornerBilinear := cornerBilinearOf 0 shift_010 mixed_010

private theorem check_010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010) (cross:=mixed_010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010) (ps:=profiles) box_010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt20 pt56 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw224,pw15,pw176,pw259] (by decide +kernel) (gx:=gap15Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def pw260 := cornerPower qLo qHi (171567/524288:ℚ) (1702461808703,1702461808727) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (302639/524288:ℚ) (4185589042987,4185589043015) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (352721/524288:ℚ) (5335397405220,5335397405245) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (221649/524288:ℚ) (2554912064487,2554912064514) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw13,pw86,![pw260,pw261,pw262,pw263]⟩

private def pw264 := cornerPower qLo qHi (26107501/33554432:ℚ) (6718363756350,6718363756371) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (17718893/33554432:ℚ) (3634701991741,3634701991769) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (24224147/33554432:ℚ) (5966581673610,5966581673634) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (941677/33554432:ℚ) (34703975376,34703975380) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw264,pw265,pw266,pw267]⟩

private def gap37Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap37 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw268 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.1)

private def shift_01100 : Fin 3 → ℚ := ![(239761/2097152:ℚ), (39433/524288:ℚ), (-6951947/8388608:ℚ)]

private def mixed_01100 : ℚ := (-106671/1048576:ℚ)

private def form_01100 : CornerBilinear := cornerBilinearOf 0 shift_01100 mixed_01100

private theorem check_01100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100) (cross:=mixed_01100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100) (ps:=profiles) box_01100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt47 pt58 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw268,pw232,pw15,pw33] (by decide +kernel) (gx:=gap2Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private def box_01101 : RayRectangle := box_0110.half true true

private def pw269 := cornerPower qLo qHi (20910721/16777216:ℚ) (14177519558285,14177519558322) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (8327809/16777216:ℚ) (3295122920479,3295122920507) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (12643711/16777216:ℚ) (6386968142893,6386968142916) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw269,pw270,pw271,pw270]⟩

private def pw272 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw273 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.1)

private def shift_01101 : Fin 3 → ℚ := ![(608399/4194304:ℚ), (61061/1048576:ℚ), (-7467455/8388608:ℚ)]

private def mixed_01101 : ℚ := (-71061/1048576:ℚ)

private def form_01101 : CornerBilinear := cornerBilinearOf 0 shift_01101 mixed_01101

private theorem check_01101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101) (cross:=mixed_01101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101) (ps:=profiles) box_01101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt55 pt59 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw272,pw224,pw108,pw273] (by decide +kernel) (gx:=gap2Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private theorem check_0110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_split box_0110 true check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half false true

private def pw274 := cornerPower qLo qHi (46152123/33554432:ℚ) (16573912759921,16573912759981) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (12597691/33554432:ℚ) (2116720591086,2116720591111) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (20956741/33554432:ℚ) (4742334953580,4742334953606) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw86,pw0,![pw274,pw275,pw276,pw275]⟩

private def gap38Cap : ℚ := 4*(pw30.cert.values.hi)

private theorem gap38 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_uniform pw30 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap39Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap39 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw277 := cornerPower (2-qHi) (2-qLo) (32/45:ℚ) (8680575036273,8680575036307) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.1)

private def pw278 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0111 : Fin 3 → ℚ := ![(224399/2097152:ℚ), (24071/524288:ℚ), (-14392883/16777216:ℚ)]

private def mixed_0111 : ℚ := (-328945/4194304:ℚ)

private def form_0111 : CornerBilinear := cornerBilinearOf 0 shift_0111 mixed_0111

private theorem check_0111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111) (cross:=mixed_0111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111) (ps:=profiles) box_0111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt58 pt60 pt57 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw277,pw278,pw268,pw36] (by decide +kernel) (gx:=gap38Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel) hx hy)

private theorem check_011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 false check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 true check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def pw279 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw280 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pt62 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw279,pw279,pw279,pw280]⟩

private def pw281 := cornerPower qLo qHi (66169497/33554432:ℚ) (29337157251162,29337157251377) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (939367/33554432:ℚ) (34569142307,34569142311) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw281,pw282,pw282,pw282]⟩

private def gap40Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap40 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw283 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_1 : Fin 3 → ℚ := ![(343439/8388608:ℚ), (-230197/16777216:ℚ), (-13284569/16777216:ℚ)]

private def mixed_1 : ℚ := (-3009961/16777216:ℚ)

private def form_1 : CornerBilinear := cornerBilinearOf 0 shift_1 mixed_1

private theorem check_1 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1) (cross:=mixed_1)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1) (ps:=profiles) box_1 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt56 pt61 pt62 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw283,pw278,pw273,pw283] (by decide +kernel) (gx:=gap39Cap) (gy:=gap40Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel) hx hy)

private theorem check_root : AdaptiveCornerCheck 0 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 6 → Fin 4 → ℚ := ![![(607/7920:ℚ), (911/1980:ℚ), (1223/2640:ℚ), (0:ℚ)], ![(607/8000:ℚ), (911/2000:ℚ), (3669/8000:ℚ), (1/100:ℚ)], ![(607/7920:ℚ), (223/495:ℚ), (749/1584:ℚ), (0:ℚ)], ![(607/8000:ℚ), (223/500:ℚ), (749/1600:ℚ), (1/100:ℚ)], ![(59/880:ℚ), (911/1980:ℚ), (749/1584:ℚ), (0:ℚ)], ![(531/8000:ℚ), (911/2000:ℚ), (749/1600:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(1223/2640:ℚ), (911/1980:ℚ), (607/7920:ℚ)], ![(3836451009/8388608000:ℚ), (3833388159/8388608000:ℚ), (11230763/131072000:ℚ)], ![(749/1584:ℚ), (223/495:ℚ), (607/7920:ℚ)], ![(783258211/1677721600:ℚ), (3753548233/8388608000:ℚ), (89846089/1048576000:ℚ)], ![(749/1584:ℚ), (911/1980:ℚ), (59/880:ℚ)], ![(391578927/838860800:ℚ), (3833614649/8388608000:ℚ), (639204081/8388608000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 6, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 0 x y) h := by
  have hX : box_root.horizontal.Contains x := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hx
  have hY : box_root.vertical.Contains y := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hy
  obtain ⟨h,H⟩ := check_root x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaExplicitHighZeroBox10101000Ray0
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaExplicitHighZeroBox10100100Ray0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(607/7920:ℚ), (289/660:ℚ), (769/1584:ℚ), (0:ℚ)],![(769/1584:ℚ), (289/660:ℚ), (607/7920:ℚ)]⟩,
  ⟨![(607/8000:ℚ), (867/2000:ℚ), (769/1600:ℚ), (1/100:ℚ)],![(79713567/167772160:ℚ), (1842401379/4194304000:ℚ), (179531723/2097152000:ℚ)]⟩,
  ⟨![(607/7920:ℚ), (377/880:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (377/880:ℚ), (607/7920:ℚ)]⟩,
  ⟨![(607/8000:ℚ), (3393/8000:ℚ), (49/100:ℚ), (1/100:ℚ)],![(81286431/167772160:ℚ), (3606159563/8388608000:ℚ), (718126887/8388608000:ℚ)]⟩,
  ⟨![(133/1980:ℚ), (289/660:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (289/660:ℚ), (133/1980:ℚ)]⟩,
  ⟨![(133/2000:ℚ), (867/2000:ℚ), (49/100:ℚ), (1/100:ℚ)],![(162544517/335544320:ℚ), (3685416163/8388608000:ℚ), (19986841/262144000:ℚ)]⟩
]

private def profiles : List CornerProfile := rayProfiles.map (fun p => cornerProfileOf 0 p.weights p.coefficients)

private theorem hp : profiles.Forall (fun p => p.Nonneg) := by decide +kernel

private theorem qloPos : 0 < qLo := by norm_num [qLo]

private theorem qhiTwo : qHi < 2 := by norm_num [qHi]

private theorem qBounds : (qLo:ℝ) ≤ criticalQ ∧ criticalQ ≤ (qHi:ℝ) :=
  criticalQ_tight_rational_bounds

private theorem qOne : 1 < criticalQ :=
  (show (1:ℝ) < (qLo:ℝ) by norm_num [qLo]).trans_le qBounds.1

private theorem qTwo : criticalQ ≤ 2 :=
  qBounds.2.trans (by norm_num [qHi])

private theorem qloOne : 1 ≤ qLo := by norm_num [qLo]

private theorem qloStrict : 1 < qLo := by norm_num [qLo]

private theorem hOmitted : rayProfiles.Forall RayProfile.OmittedCoherent := by decide +kernel

private def box_root : RayRectangle := RayRectangle.root

private def box_0 : RayRectangle := box_root.half false false

private def box_00 : RayRectangle := box_0.half false false

private def box_000 : RayRectangle := box_00.half true false

private def box_0000 : RayRectangle := box_000.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.1)

private def pw1 := cornerPower qLo qHi (3312195/4194304:ℚ) (6878149221968,6878149221989) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (5076413/4194304:ℚ) (13532832441423,13532832441454) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw1,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (HlawkaLower.criticalCornerPowers.1.1)

private def pw4 := cornerPower qLo qHi (11322101/33554432:ℚ) (1787221782876,1787221782899) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (39009547/33554432:ℚ) (12696670711374,12696670711397) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (28099317/33554432:ℚ) (7548698798821,7548698798838) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (4837533/8388608:ℚ) (4179164044289,4179164044317) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (7745379/8388608:ℚ) (8812222317015,8812222317026) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (9031837/8388608:ℚ) (11242306189832,11242306189844) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw8,pw7,pw9]⟩

private def pw10 := cornerPower qLo qHi (4462477/33554432:ℚ) (408598928125,408598928136) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (29091955/33554432:ℚ) (7975699885248,7975699885263) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (21239693/33554432:ℚ) (4844219593290,4844219593317) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw12,pw12]⟩

private def pw13 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (HlawkaLower.criticalCornerPowers.1.2.2.2.1)

private def pw14 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.1)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw16 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.1)

private def pw17 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw18 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0000 : Fin 3 → ℚ := ![(-109891/8388608:ℚ), (454197/2097152:ℚ), (-6211243/8388608:ℚ)]

private def mixed_0000 : ℚ := (71951/1048576:ℚ)

private def form_0000 : CornerBilinear := cornerBilinearOf 0 shift_0000 mixed_0000

private theorem check_0000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000) (cross:=mixed_0000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000) (ps:=profiles) box_0000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw16,pw17,pw18] (by decide +kernel) (gx:=gap0Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_0001 : RayRectangle := box_000.half true true

private def pw19 := cornerPower qLo qHi (0:ℚ) (0,0) (HlawkaLower.criticalCornerPowers.1.2.2.1)

private def pw20 := cornerPower qLo qHi (2031831/33554432:ℚ) (117417791757,117417791764) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (35586263/33554432:ℚ) (10976605176936,10976605176946) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (31522601/33554432:ℚ) (9057396505408,9057396505418) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw19,![pw20,pw21,pw22,pw20]⟩

private def pw23 := cornerPower qLo qHi (8900699/33554432:ℚ) (1220520996944,1220520996964) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (25677915/33554432:ℚ) (6543995523175,6543995523196) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (24653733/33554432:ℚ) (6135154481710,6135154481734) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (7876517/33554432:ℚ) (1005540933967,1005540933985) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw19,![pw23,pw24,pw25,pw26]⟩

private def gap1Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw27 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw28 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.1)

private def pw29 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.1)

private def pw30 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (HlawkaLower.criticalCornerPowers.2.2.1.1)

private def shift_0001 : Fin 3 → ℚ := ![(1007649/16777216:ℚ), (379935/2097152:ℚ), (-1245953/2097152:ℚ)]

private def mixed_0001 : ℚ := (-2311/1048576:ℚ)

private def form_0001 : CornerBilinear := cornerBilinearOf 0 shift_0001 mixed_0001

private theorem check_0001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001) (cross:=mixed_0001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001) (ps:=profiles) box_0001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt3 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw28,pw29,pw30] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private theorem check_000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_split box_000 true check_0000 check_0001

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half true false

private def box_00100 : RayRectangle := box_0010.half false false

private def box_001000 : RayRectangle := box_00100.half true false

private def box_0010000 : RayRectangle := box_001000.half true false

private def pw31 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.1)

private def pw32 := cornerPower qLo qHi (2748981/16777216:ℚ) (568768619804,568768619818) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (17429045/16777216:ℚ) (10622750624045,10622750624053) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (16125387/16777216:ℚ) (9391245464409,9391245464415) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw0,pw31,![pw32,pw33,pw34,pw32]⟩

private def pw35 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw36 := cornerPower qLo qHi (2690837/16777216:ℚ) (549819685335,549819685349) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (15273749/16777216:ℚ) (8617362217247,8617362217258) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (14086379/16777216:ℚ) (7579993128239,7579993128256) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (1503467/16777216:ℚ) (218550639598,218550639606) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw35,pw19,![pw36,pw37,pw38,pw39]⟩

private def pw40 := cornerPower qLo qHi (1107495/4194304:ℚ) (1211678633809,1211678633829) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (3728935/4194304:ℚ) (8299422909758,8299422909772) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (3611097/4194304:ℚ) (7887594022906,7887594022922) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (58919/4194304:ℚ) (11587994275,11587994279) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw35,pw31,![pw40,pw41,pw42,pw43]⟩

private def pw44 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap2Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw44.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw45 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.1)

private def gap3Cap : ℚ := 4*(pw45.cert.values.hi)

private theorem gap3 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_uniform pw45 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw46 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw47 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.1)

private def pw48 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (HlawkaLower.criticalCornerPowers.2.1.1)

private def shift_0010000 : Fin 3 → ℚ := ![(1346013/16777216:ℚ), (844461/4194304:ℚ), (-1417599/2097152:ℚ)]

private def mixed_0010000 : ℚ := (-12155/524288:ℚ)

private def form_0010000 : CornerBilinear := cornerBilinearOf 0 shift_0010000 mixed_0010000

private theorem check_0010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010000) (cross:=mixed_0010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010000) (ps:=profiles) box_0010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt6 pt7 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw46,pw47,pw29,pw48] (by decide +kernel) (gx:=gap2Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_0010001 : RayRectangle := box_001000.half true true

private def pw49 := cornerPower qLo qHi (9122961/33554432:ℚ) (1269179076943,1269179076963) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (34288785/33554432:ℚ) (10349089484127,10349089484133) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (32820079/33554432:ℚ) (9655351376697,9655351376702) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw49,pw50,pw51,pw49]⟩

private def pw52 := cornerPower qLo qHi (12472391/33554432:ℚ) (2083448840648,2083448840673) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (29249607/33554432:ℚ) (8044312135494,8044312135508) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (29470649/33554432:ℚ) (8140877311861,8140877311876) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (4083783/33554432:ℚ) (355021809445,355021809456) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw35,pw13,![pw52,pw53,pw54,pw55]⟩

private def pw56 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap4Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw56.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw56 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw57 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw58 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.1)

private def shift_0010001 : Fin 3 → ℚ := ![(1405989/16777216:ℚ), (409869/2097152:ℚ), (-1477575/2097152:ℚ)]

private def mixed_0010001 : ℚ := (1571/65536:ℚ)

private def form_0010001 : CornerBilinear := cornerBilinearOf 0 shift_0010001 mixed_0010001

private theorem check_0010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010001) (cross:=mixed_0010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010001) (ps:=profiles) box_0010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt9 pt8 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw57,pw47,pw58,pw46] (by decide +kernel) (gx:=gap2Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private theorem check_001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000 :=
  adaptiveCornerCheck_split box_001000 true check_0010000 check_0010001

private def box_001001 : RayRectangle := box_00100.half true true

private def box_0010010 : RayRectangle := box_001001.half false false

private def box_00100100 : RayRectangle := box_0010010.half false false

private def box_001001000 : RayRectangle := box_00100100.half true false

private def pw59 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.1)

private def pw60 := cornerPower qLo qHi (12827167/33554432:ℚ) (2178157697890,2178157697916) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (33798687/33554432:ℚ) (10115620621553,10115620621556) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (33310177/33554432:ℚ) (9884870665459,9884870665463) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw0,pw59,![pw60,pw61,pw62,pw60]⟩

private def pw63 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw64 := cornerPower qLo qHi (4879569/16777216:ℚ) (1412289391815,1412289391836) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (16413905/16777216:ℚ) (9658956441244,9658956441250) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (16091951/16777216:ℚ) (9360400603504,9360400603511) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (3830993/16777216:ℚ) (962479571477,962479571495) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw63,pw13,![pw64,pw65,pw66,pw67]⟩

private def pw68 := cornerPower qLo qHi (13419227/33554432:ℚ) (2339642135099,2339642135125) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (32293595/33554432:ℚ) (9411016409870,9411016409877) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (32718117/33554432:ℚ) (9607851681024,9607851681030) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (11322075/33554432:ℚ) (1787215277933,1787215277957) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw63,pw59,![pw68,pw69,pw70,pw71]⟩

private def pw72 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.1)

private def pw73 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.1)

private def gap5Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-15/16:ℚ) pw73.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw73 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw74 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap6Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw74.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw74 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw75 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw76 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.1)

private def shift_001001000 : Fin 3 → ℚ := ![(3472091/16777216:ℚ), (324165/1048576:ℚ), (-450591/1048576:ℚ)]

private def mixed_001001000 : ℚ := (44117/131072:ℚ)

private def form_001001000 : CornerBilinear := cornerBilinearOf 0 shift_001001000 mixed_001001000

private theorem check_001001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001001000) (cross:=mixed_001001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001001000) (ps:=profiles) box_001001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt11 pt12 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw75,pw76,pw58,pw75] (by decide +kernel) (gx:=gap5Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_001001001 : RayRectangle := box_00100100.half true true

private theorem check_001001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001001 :=
  adaptiveCornerCheck_omitted (r:=box_001001001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(2398568731244,2398568731270),
    (5064145854069,5064145854135),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100100 :=
  adaptiveCornerCheck_split box_00100100 true check_001001000 check_001001001

private def box_00100101 : RayRectangle := box_0010010.half false true

private def pw77 := cornerPower qLo qHi (2185201/4194304:ℚ) (3557857288979,3557857289006) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (4020209/4194304:ℚ) (9350155262010,9350155262018) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (4106255/4194304:ℚ) (9669325342775,9669325342780) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (1923057/4194304:ℚ) (2905523015209,2905523015236) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw63,pw3,![pw77,pw78,pw79,pw80]⟩

private def pw81 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.1)

private def pw82 := cornerPower qLo qHi (5327713/16777216:ℚ) (1623322651094,1623322651116) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (15813473/16777216:ℚ) (9104962002716,9104962002725) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (15643807/16777216:ℚ) (8950615194401,8950615194411) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (3230561/16777216:ℚ) (734600699768,734600699784) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw81,pw13,![pw82,pw83,pw84,pw85]⟩

private def pw86 := cornerPower qLo qHi (18056295/33554432:ℚ) (3745009386119,3745009386147) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (30639207/33554432:ℚ) (8658402531039,8658402531050) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (32275353/33554432:ℚ) (9402591993664,9402591993670) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (13861991/33554432:ℚ) (2463170159420,2463170159446) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw81,pw3,![pw86,pw87,pw88,pw89]⟩

private def pw90 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap7Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-7/8:ℚ) pw90.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw90 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap8Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw74.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw74 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw91 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.1)

private def pw92 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.1)

private def shift_00100101 : Fin 3 → ℚ := ![(-3527787/16777216:ℚ), (-169313/1048576:ℚ), (1295849/4194304:ℚ)]

private def mixed_00100101 : ℚ := (321601/262144:ℚ)

private def form_00100101 : CornerBilinear := cornerBilinearOf 0 shift_00100101 mixed_00100101

private theorem check_00100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100101) (cross:=mixed_00100101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100101) (ps:=profiles) box_00100101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt14 pt15 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw91,pw58,pw58,pw92] (by decide +kernel) (gx:=gap7Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_0010010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010010 :=
  adaptiveCornerCheck_split box_0010010 false check_00100100 check_00100101

private def box_0010011 : RayRectangle := box_001001.half false true

private def pw93 := cornerPower qLo qHi (19920541/33554432:ℚ) (4376099646420,4376099646447) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (28309149/33554432:ℚ) (7638238075336,7638238075353) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (30411107/33554432:ℚ) (8556459657918,8556459657930) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (11531933/33554432:ℚ) (1840003549950,1840003549974) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw35,pw3,![pw93,pw94,pw95,pw96]⟩

private def gap9Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw44.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw97 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw98 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.1)

private def shift_0010011 : Fin 3 → ℚ := ![(1134871/16777216:ℚ), (81867/524288:ℚ), (-884383/1048576:ℚ)]

private def mixed_0010011 : ℚ := (-47281/524288:ℚ)

private def form_0010011 : CornerBilinear := cornerBilinearOf 0 shift_0010011 mixed_0010011

private theorem check_0010011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010011) (cross:=mixed_0010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010011) (ps:=profiles) box_0010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt16 pt10 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw97,pw29,pw29,pw98] (by decide +kernel) (gx:=gap9Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001 :=
  adaptiveCornerCheck_split box_001001 false check_0010010 check_0010011

private theorem check_00100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100 :=
  adaptiveCornerCheck_split box_00100 true check_001000 check_001001

private def box_00101 : RayRectangle := box_0010.half false true

private def pw99 := cornerPower qLo qHi (23712977/33554432:ℚ) (5768262451845,5768262451869) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (26618671/33554432:ℚ) (6928043198053,6928043198073) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (6935761/33554432:ℚ) (821951656525,821951656542) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw99,pw99,pw100,pw101]⟩

private def gap10Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap11Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap11 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw102 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.1)

private def shift_00101 : Fin 3 → ℚ := ![(838467/16777216:ℚ), (675279/4194304:ℚ), (-1742623/2097152:ℚ)]

private def mixed_00101 : ℚ := (-273411/2097152:ℚ)

private def form_00101 : CornerBilinear := cornerBilinearOf 0 shift_00101 mixed_00101

private theorem check_00101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00101) (cross:=mixed_00101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00101) (ps:=profiles) box_00101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt17 pt5 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw73,pw73,pw27] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private theorem check_0010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_split box_0010 false check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private def box_001100 : RayRectangle := box_00110.half false false

private def box_0011000 : RayRectangle := box_001100.half true false

private def box_00110000 : RayRectangle := box_0011000.half false false

private def box_001100000 : RayRectangle := box_00110000.half true false

private def box_0011000000 : RayRectangle := box_001100000.half false false

private theorem check_0011000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011000000 :=
  adaptiveCornerCheck_omitted (r:=box_0011000000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(4017478628693,4017478628721),
    (6666666666663,6666666666715),
    (7596218781107,7596218781148)⟩,⟨(3842044763828,3842044763856),
    (6419674209098,6419674209153),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0011000001 : RayRectangle := box_001100000.half false true

private theorem check_0011000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011000001 :=
  adaptiveCornerCheck_omitted (r:=box_0011000001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(4017478628693,4017478628721),
    (6666666666663,6666666666715),
    (7596218781107,7596218781148)⟩,⟨(3499936163738,3499936163766),
    (6165745954114,6165745954171),
    (7371682281898,7371682281942)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100000 :=
  adaptiveCornerCheck_split box_001100000 false check_0011000000 check_0011000001

private def box_001100001 : RayRectangle := box_00110000.half true true

private def box_0011000010 : RayRectangle := box_001100001.half false false

private def box_00110000100 : RayRectangle := box_0011000010.half true false

private theorem check_00110000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110000100 :=
  adaptiveCornerCheck_omitted (r:=box_00110000100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(5129342821721,5129342821747),
    (7596218781107,7596218781148),
    (8031758343689,8031758343724)⟩,⟨(4937128221282,4937128221309),
    (7371682281898,7371682281942),
    (8031758343689,8031758343724)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00110000101 : RayRectangle := box_0011000010.half true true

private theorem check_00110000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110000101 :=
  adaptiveCornerCheck_omitted (r:=box_00110000101) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(5924903518724,5924903518747),
    (8031758343689,8031758343724),
    (8451144436577,8451144436606)⟩,⟨(5722058739749,5722058739773),
    (7816141442623,7816141442661),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0011000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011000010 :=
  adaptiveCornerCheck_split box_0011000010 true check_00110000100 check_00110000101

private def box_0011000011 : RayRectangle := box_001100001.half false true

private theorem check_0011000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011000011 :=
  adaptiveCornerCheck_omitted (r:=box_0011000011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(5521833861285,5521833861310),
    (7596218781107,7596218781148),
    (8451144436577,8451144436606)⟩,⟨(4937128221282,4937128221309),
    (7142184228789,7142184228836),
    (8243344026051,8243344026083)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100001 :=
  adaptiveCornerCheck_split box_001100001 false check_0011000010 check_0011000011

private theorem check_00110000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110000 :=
  adaptiveCornerCheck_split box_00110000 true check_001100000 check_001100001

private def box_00110001 : RayRectangle := box_0011000.half false true

private def box_001100010 : RayRectangle := box_00110001.half true false

private theorem check_001100010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100010 :=
  adaptiveCornerCheck_omitted (r:=box_001100010) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(4017478628693,4017478628721),
    (6666666666663,6666666666715),
    (7596218781107,7596218781148)⟩,⟨(3009222285514,3009222285541),
    (5634096291049,5634096291111),
    (7142184228789,7142184228836)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001100011 : RayRectangle := box_00110001.half true true

private theorem check_001100011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100011 :=
  adaptiveCornerCheck_omitted (r:=box_001100011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(5521833861285,5521833861310),
    (7596218781107,7596218781148),
    (8451144436577,8451144436606)⟩,⟨(4376936354876,4376936354903),
    (6666666666663,6666666666715),
    (8031758343689,8031758343724)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00110001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110001 :=
  adaptiveCornerCheck_split box_00110001 true check_001100010 check_001100011

private theorem check_0011000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011000 :=
  adaptiveCornerCheck_split box_0011000 false check_00110000 check_00110001

private def box_0011001 : RayRectangle := box_001100.half true true

private def box_00110010 : RayRectangle := box_0011001.half false false

private def box_001100100 : RayRectangle := box_00110010.half true false

private def box_0011001000 : RayRectangle := box_001100100.half false false

private def box_00110010000 : RayRectangle := box_0011001000.half true false

private theorem check_00110010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110010000 :=
  adaptiveCornerCheck_omitted (r:=box_00110010000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(6762016379352,6762016379372),
    (8451144436577,8451144436606),
    (8856253776909,8856253776931)⟩,⟨(6548922897766,6548922897788),
    (8243344026051,8243344026083),
    (8856253776909,8856253776931)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00110010001 : RayRectangle := box_0011001000.half true true

private theorem check_00110010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110010001 :=
  adaptiveCornerCheck_omitted (r:=box_00110010001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(7639265736443,7639265736460),
    (8856253776909,8856253776931),
    (9248618931175,9248618931191)⟩,⟨(7416262031325,7416262031343),
    (8655380965571,8655380965596),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0011001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011001000 :=
  adaptiveCornerCheck_split box_0011001000 true check_00110010000 check_00110010001

private def box_0011001001 : RayRectangle := box_001100100.half false true

private theorem check_0011001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011001001 :=
  adaptiveCornerCheck_omitted (r:=box_0011001001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(7195706193738,7195706193757),
    (8451144436577,8451144436606),
    (9248618931175,9248618931191)⟩,⟨(6548922897766,6548922897788),
    (8031758343689,8031758343724),
    (9053944576526,9053944576545)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100100 :=
  adaptiveCornerCheck_split box_001100100 false check_0011001000 check_0011001001

private def box_001100101 : RayRectangle := box_00110010.half true true

private def box_0011001010 : RayRectangle := box_001100101.half false false

private def box_00110010100 : RayRectangle := box_0011001010.half false false

private def box_001100101000 : RayRectangle := box_00110010100.half true false

private theorem check_001100101000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100101000 :=
  adaptiveCornerCheck_omitted (r:=box_001100101000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9876458053070,9876458053074),
    (10000000000000,10000000000000),
    (9908301040253,9908301040258)⟩,⟨(8555388077909,8555388077921),
    (9248618931175,9248618931191),
    (9629511313651,9629511313660)⟩,⟨(8438786884725,8438786884738),
    (9151649036351,9151649036368),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001100101001 : RayRectangle := box_00110010100.half true true

private def pw103 := cornerPower qLo qHi (7760409/8388608:ℚ) (8839340906516,8839340906527) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (8284697/8388608:ℚ) (9804380751360,9804380751365) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (8492519/8388608:ℚ) (10197041883761,10197041883765) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw0,pw63,![pw103,pw104,pw105,pw103]⟩

private def pw106 := cornerPower qLo qHi (32975059/33554432:ℚ) (9727715302750,9727715302755) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (34133805/33554432:ℚ) (10275048901153,10275048901158) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw106,pw106,pw107,pw106]⟩

private def pw108 := cornerPower qLo qHi (63/64:ℚ) (9753483836499,9753483836504) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (31267027/33554432:ℚ) (8941282460106,8941282460115) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (32839891/33554432:ℚ) (9664590961094,9664590961100) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (33744685/33554432:ℚ) (10090015992052,10090015992056) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (30742739/33554432:ℚ) (8704820128091,8704820128102) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw108,pw63,![pw109,pw110,pw111,pw112]⟩

private def pw113 := cornerPower qLo qHi (8301591/8388608:ℚ) (9836087659425,9836087659429) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (8170519/8388608:ℚ) (9591082423061,9591082423067) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (8475625/8388608:ℚ) (10164909989447,10164909989451) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw108,pw0,![pw113,pw114,pw115,pw114]⟩

private def pw116 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.1)

private def pw117 := cornerPower (2-qHi) (2-qLo) (64/63:ℚ) (10065575659940,10065575659944) (by decide +kernel)

private def gap12Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-63/64:ℚ) pw117.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-63/64:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw117 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap13Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (1:ℚ) pw73.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw73 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001100101001 : Fin 3 → ℚ := ![(5989341/16777216:ℚ), (125463/262144:ℚ), (-1263343/1048576:ℚ)]

private def mixed_001100101001 : ℚ := (-2957/8192:ℚ)

private def form_001100101001 : CornerBilinear := cornerBilinearOf 0 shift_001100101001 mixed_001100101001

private theorem check_001100101001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001100101001) (cross:=mixed_001100101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001100101001) (ps:=profiles) box_001100101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt20 pt21 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw58,pw58,pw76,pw58] (by decide +kernel) (gx:=gap12Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private theorem check_00110010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110010100 :=
  adaptiveCornerCheck_split box_00110010100 true check_001100101000 check_001100101001

private def box_00110010101 : RayRectangle := box_0011001010.half false true

private theorem check_00110010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110010101 :=
  adaptiveCornerCheck_omitted (r:=box_00110010101) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9631079216065,9631079216070),
    (9908301040253,9908301040258),
    (9815995952123,9815995952130)⟩,⟨(9027666856548,9027666856557),
    (9248618931175,9248618931191),
    (10000000000000,10000000000000)⟩,⟨(8672578755516,8672578755527),
    (9053944576526,9053944576545),
    (9908301040253,9908301040258)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0011001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011001010 :=
  adaptiveCornerCheck_split box_0011001010 false check_00110010100 check_00110010101

private def box_0011001011 : RayRectangle := box_001100101.half false true

private theorem check_0011001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011001011 :=
  adaptiveCornerCheck_omitted (r:=box_0011001011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(9027666856548,9027666856557),
    (9248618931175,9248618931191),
    (10000000000000,10000000000000)⟩,⟨(8322777298077,8322777298090),
    (8856253776909,8856253776931),
    (9815995952123,9815995952130)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100101 :=
  adaptiveCornerCheck_split box_001100101 false check_0011001010 check_0011001011

private theorem check_00110010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110010 :=
  adaptiveCornerCheck_split box_00110010 true check_001100100 check_001100101

private def box_00110011 : RayRectangle := box_0011001.half false true

private def box_001100110 : RayRectangle := box_00110011.half true false

private theorem check_001100110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100110 :=
  adaptiveCornerCheck_omitted (r:=box_001100110) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(7195706193738,7195706193757),
    (8451144436577,8451144436606),
    (9248618931175,9248618931191)⟩,⟨(5924903518724,5924903518747),
    (7596218781107,7596218781148),
    (8856253776909,8856253776931)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001100111 : RayRectangle := box_00110011.half true true

private theorem check_001100111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100111 :=
  adaptiveCornerCheck_omitted (r:=box_001100111) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(9027666856548,9027666856557),
    (9248618931175,9248618931191),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00110011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110011 :=
  adaptiveCornerCheck_split box_00110011 true check_001100110 check_001100111

private theorem check_0011001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011001 :=
  adaptiveCornerCheck_split box_0011001 false check_00110010 check_00110011

private theorem check_001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100 :=
  adaptiveCornerCheck_split box_001100 true check_0011000 check_0011001

private def box_001101 : RayRectangle := box_00110.half false true

private def box_0011010 : RayRectangle := box_001101.half true false

private def pw118 := cornerPower qLo qHi (13019315/16777216:ℚ) (6690295317641,6690295317662) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (15116467/16777216:ℚ) (8477140642629,8477140642642) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (16340813/16777216:ℚ) (9590873114138,9590873114143) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (10922163/16777216:ℚ) (5064600238785,5064600238812) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw81,pw35,![pw118,pw119,pw120,pw121]⟩

private def pw122 := cornerPower qLo qHi (27903335/33554432:ℚ) (7465422040823,7465422040841) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (30816921/33554432:ℚ) (8738135224035,8738135224046) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (19514727/33554432:ℚ) (4235647204333,4235647204360) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw35,pw35,![pw122,pw122,pw123,pw124]⟩

private def gap14Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw14.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0011010 : Fin 3 → ℚ := ![(1642295/16777216:ℚ), (7307/65536:ℚ), (-947811/1048576:ℚ)]

private def mixed_0011010 : ℚ := (-459/524288:ℚ)

private def form_0011010 : CornerBilinear := cornerBilinearOf 0 shift_0011010 mixed_0011010

private theorem check_0011010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011010) (cross:=mixed_0011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011010) (ps:=profiles) box_0011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt23 pt17 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw73,pw58,pw30] (by decide +kernel) (gx:=gap9Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_0011011 : RayRectangle := box_001101.half true true

private def box_00110110 : RayRectangle := box_0011011.half false false

private theorem check_00110110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110110 :=
  adaptiveCornerCheck_omitted (r:=box_00110110) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(5924903518724,5924903518747),
    (7142184228789,7142184228836),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00110111 : RayRectangle := box_0011011.half false true

private theorem check_00110111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110111 :=
  adaptiveCornerCheck_omitted (r:=box_00110111) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6762016379352,6762016379372),
    (8856253776909,8856253776931),
    (8451144436577,8451144436606)⟩,⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(5129342821721,5129342821747),
    (6666666666663,6666666666715),
    (8856253776909,8856253776931)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0011011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011011 :=
  adaptiveCornerCheck_split box_0011011 false check_00110110 check_00110111

private theorem check_001101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001101 :=
  adaptiveCornerCheck_split box_001101 true check_0011010 check_0011011

private theorem check_00110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_split box_00110 false check_001100 check_001101

private def box_00111 : RayRectangle := box_0011.half false true

private def pw125 := cornerPower qLo qHi (17833671/16777216:ℚ) (11016269701522,11016269701533) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (13639367/16777216:ℚ) (7202299354360,7202299354379) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (15720761/16777216:ℚ) (9020500295500,9020500295510) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw35,pw0,![pw125,pw126,pw127,pw126]⟩

private def pw128 := cornerPower qLo qHi (39511397/33554432:ℚ) (12956531075983,12956531076008) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (22734181/33554432:ℚ) (5395472377607,5395472377633) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (27597467/33554432:ℚ) (7336135137053,7336135137071) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw128,pw129,pw130,pw129]⟩

private def gap15Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00111 : Fin 3 → ℚ := ![(1381025/16777216:ℚ), (453487/4194304:ℚ), (-3756525/4194304:ℚ)]

private def mixed_00111 : ℚ := (-51619/2097152:ℚ)

private def form_00111 : CornerBilinear := cornerBilinearOf 0 shift_00111 mixed_00111

private theorem check_00111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111) (cross:=mixed_00111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111) (ps:=profiles) box_00111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt25 pt18 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw28,pw17,pw73,pw17] (by decide +kernel) (gx:=gap10Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_0011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011 :=
  adaptiveCornerCheck_split box_0011 false check_00110 check_00111

private theorem check_001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001 :=
  adaptiveCornerCheck_split box_001 true check_0010 check_0011

private theorem check_00 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_split box_00 true check_000 check_001

private def box_01 : RayRectangle := box_0.half false true

private def box_010 : RayRectangle := box_01.half true false

private def pw131 := cornerPower qLo qHi (3184561/8388608:ℚ) (2154273571977,2154273572002) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (5204047/8388608:ℚ) (4692022668794,4692022668821) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (11573169/8388608:ℚ) (16653984447368,16653984447428) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw19,pw0,![pw131,pw132,pw131,pw133]⟩

private def pw134 := cornerPower qLo qHi (16239571/33554432:ℚ) (3165620911156,3165620911184) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (17314861/33554432:ℚ) (3504219697805,3504219697832) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw19,pw19,![pw134,pw134,pw135,pw135]⟩

private def gap16Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap16 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw136 := cornerPower (2-qHi) (2-qLo) (32/45:ℚ) (8680575036273,8680575036307) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.1)

private def shift_010 : Fin 3 → ℚ := ![(537645/16777216:ℚ), (131217/1048576:ℚ), (-12200599/16777216:ℚ)]

private def mixed_010 : ℚ := (-90873/1048576:ℚ)

private def form_010 : CornerBilinear := cornerBilinearOf 0 shift_010 mixed_010

private theorem check_010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010) (cross:=mixed_010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010) (ps:=profiles) box_010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt5 pt27 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw97,pw73,pw44,pw136] (by decide +kernel) (gx:=gap1Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def pw137 := cornerPower qLo qHi (6260987/16777216:ℚ) (2096591683485,2096591683510) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (10455291/16777216:ℚ) (4725790062677,4725790062704) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (10516229/16777216:ℚ) (4769520579314,4769520579341) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (6321925/16777216:ℚ) (2129026477564,2129026477589) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw13,pw19,![pw137,pw138,pw139,pw140]⟩

private def pw141 := cornerPower qLo qHi (43430679/33554432:ℚ) (15051849304250,15051849304295) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (18264855/33554432:ℚ) (3813801184524,3813801184552) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (23678185/33554432:ℚ) (5754854239765,5754854239789) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw141,pw142,pw143,pw142]⟩

private def gap17Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw74.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw74 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap18Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap18 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw144 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.1)

private def pw145 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.1)

private def pw146 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.1)

private def shift_0110 : Fin 3 → ℚ := ![(633967/16777216:ℚ), (573029/4194304:ℚ), (-1803687/2097152:ℚ)]

private def mixed_0110 : ℚ := (-298007/4194304:ℚ)

private def form_0110 : CornerBilinear := cornerBilinearOf 0 shift_0110 mixed_0110

private theorem check_0110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110) (cross:=mixed_0110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110) (ps:=profiles) box_0110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt26 pt29 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw144,pw145,pw17,pw146] (by decide +kernel) (gx:=gap17Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_0111 : RayRectangle := box_011.half false true

private def pw147 := cornerPower qLo qHi (47440585/33554432:ℚ) (17313249537767,17313249537834) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (13886153/33554432:ℚ) (2469978510929,2469978510955) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (19668279/33554432:ℚ) (4288592700251,4288592700279) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw19,pw0,![pw147,pw148,pw149,pw148]⟩

private def gap19Cap : ℚ := 4*(pw31.cert.values.hi)

private theorem gap19 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_uniform pw31 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw150 := cornerPower (2-qHi) (2-qLo) (16/23:ℚ) (8601750288023,8601750288059) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.1)

private def pw151 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.1)

private def shift_0111 : Fin 3 → ℚ := ![(537645/16777216:ℚ), (476707/4194304:ℚ), (-7211899/8388608:ℚ)]

private def mixed_0111 : ℚ := (-292309/4194304:ℚ)

private def form_0111 : CornerBilinear := cornerBilinearOf 0 shift_0111 mixed_0111

private theorem check_0111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111) (cross:=mixed_0111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111) (ps:=profiles) box_0111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt30 pt28 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw150,pw151,pw102,pw91] (by decide +kernel) (gx:=gap19Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private theorem check_011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 false check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 true check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def pw152 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw153 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pt32 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw152,pw152,pw152,pw153]⟩

private def pw154 := cornerPower qLo qHi (66169497/33554432:ℚ) (29337157251162,29337157251377) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (939367/33554432:ℚ) (34569142307,34569142311) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw154,pw155,pw155,pw155]⟩

private def gap20Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap20 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw156 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_1 : Fin 3 → ℚ := ![(-1147909/33554432:ℚ), (2061271/33554432:ℚ), (-26624397/33554432:ℚ)]

private def mixed_1 : ℚ := (-5964663/33554432:ℚ)

private def form_1 : CornerBilinear := cornerBilinearOf 0 shift_1 mixed_1

private theorem check_1 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1) (cross:=mixed_1)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1) (ps:=profiles) box_1 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt31 pt32 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw156,pw151,pw97,pw156] (by decide +kernel) (gx:=gap18Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_root : AdaptiveCornerCheck 0 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 6 → Fin 4 → ℚ := ![![(607/7920:ℚ), (289/660:ℚ), (769/1584:ℚ), (0:ℚ)], ![(607/8000:ℚ), (867/2000:ℚ), (769/1600:ℚ), (1/100:ℚ)], ![(607/7920:ℚ), (377/880:ℚ), (49/99:ℚ), (0:ℚ)], ![(607/8000:ℚ), (3393/8000:ℚ), (49/100:ℚ), (1/100:ℚ)], ![(133/1980:ℚ), (289/660:ℚ), (49/99:ℚ), (0:ℚ)], ![(133/2000:ℚ), (867/2000:ℚ), (49/100:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(769/1584:ℚ), (289/660:ℚ), (607/7920:ℚ)], ![(79713567/167772160:ℚ), (1842401379/4194304000:ℚ), (179531723/2097152000:ℚ)], ![(49/99:ℚ), (377/880:ℚ), (607/7920:ℚ)], ![(81286431/167772160:ℚ), (3606159563/8388608000:ℚ), (718126887/8388608000:ℚ)], ![(49/99:ℚ), (289/660:ℚ), (133/1980:ℚ)], ![(162544517/335544320:ℚ), (3685416163/8388608000:ℚ), (19986841/262144000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 6, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 0 x y) h := by
  have hX : box_root.horizontal.Contains x := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hx
  have hY : box_root.vertical.Contains y := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hy
  obtain ⟨h,H⟩ := check_root x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaExplicitHighZeroBox10100100Ray0
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    (let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 12 → Fin 4 → ℚ := ![![(607/7920:ℚ), (7063/15840:ℚ), (2521/5280:ℚ), (0:ℚ)], ![(607/8000:ℚ), (7063/16000:ℚ), (7563/16000:ℚ), (1/100:ℚ)], ![(397/5280:ℚ), (1181/2640:ℚ), (2521/5280:ℚ), (0:ℚ)], ![(1191/16000:ℚ), (3543/8000:ℚ), (7563/16000:ℚ), (1/100:ℚ)], ![(607/7920:ℚ), (289/660:ℚ), (769/1584:ℚ), (0:ℚ)], ![(607/8000:ℚ), (867/2000:ℚ), (769/1600:ℚ), (1/100:ℚ)], ![(2/33:ℚ), (1181/2640:ℚ), (433/880:ℚ), (0:ℚ)], ![(3/50:ℚ), (3543/8000:ℚ), (3897/8000:ℚ), (1/100:ℚ)], ![(133/1980:ℚ), (289/660:ℚ), (49/99:ℚ), (0:ℚ)], ![(133/2000:ℚ), (867/2000:ℚ), (49/100:ℚ), (1/100:ℚ)], ![(2/33:ℚ), (4/9:ℚ), (49/99:ℚ), (0:ℚ)], ![(3/50:ℚ), (11/25:ℚ), (49/100:ℚ), (1/100:ℚ)]]
      let A : Fin 12 → Fin 3 → ℚ := ![![(2521/5280:ℚ), (7063/15840:ℚ), (607/7920:ℚ)], ![(980836051/2097152000:ℚ), (3746779099/8388608000:ℚ), (718484697/8388608000:ℚ)], ![(2521/5280:ℚ), (1181/2640:ℚ), (397/5280:ℚ)], ![(3923300739/8388608000:ℚ), (3758875833/8388608000:ℚ), (176607857/2097152000:ℚ)], ![(769/1584:ℚ), (289/660:ℚ), (607/7920:ℚ)], ![(15946669/33554432:ℚ), (460418741/1048576000:ℚ), (359295411/4194304000:ℚ)], ![(433/880:ℚ), (1181/2640:ℚ), (2/33:ℚ)], ![(4043582207/8388608000:ℚ), (3759604123/8388608000:ℚ), (58542167/838860800:ℚ)], ![(49/99:ℚ), (289/660:ℚ), (133/1980:ℚ)], ![(16233509/33554432:ℚ), (3690283133/8388608000:ℚ), (639947617/8388608000:ℚ)], ![(49/99:ℚ), (4/9:ℚ), (2/33:ℚ)], ![(32541689/67108864:ℚ), (747095041/1677721600:ℚ), (58542167/838860800:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 12,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) ∧
    (let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 6 → Fin 4 → ℚ := ![![(607/7920:ℚ), (911/1980:ℚ), (1223/2640:ℚ), (0:ℚ)], ![(607/8000:ℚ), (911/2000:ℚ), (3669/8000:ℚ), (1/100:ℚ)], ![(607/7920:ℚ), (223/495:ℚ), (749/1584:ℚ), (0:ℚ)], ![(607/8000:ℚ), (223/500:ℚ), (749/1600:ℚ), (1/100:ℚ)], ![(59/880:ℚ), (911/1980:ℚ), (749/1584:ℚ), (0:ℚ)], ![(531/8000:ℚ), (911/2000:ℚ), (749/1600:ℚ), (1/100:ℚ)]]
      let A : Fin 6 → Fin 3 → ℚ := ![![(1223/2640:ℚ), (911/1980:ℚ), (607/7920:ℚ)], ![(3836451009/8388608000:ℚ), (3833388159/8388608000:ℚ), (11230763/131072000:ℚ)], ![(749/1584:ℚ), (223/495:ℚ), (607/7920:ℚ)], ![(783258211/1677721600:ℚ), (3753548233/8388608000:ℚ), (89846089/1048576000:ℚ)], ![(749/1584:ℚ), (911/1980:ℚ), (59/880:ℚ)], ![(391578927/838860800:ℚ), (3833614649/8388608000:ℚ), (639204081/8388608000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 6,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) ∧
    (let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 6 → Fin 4 → ℚ := ![![(607/7920:ℚ), (289/660:ℚ), (769/1584:ℚ), (0:ℚ)], ![(607/8000:ℚ), (867/2000:ℚ), (769/1600:ℚ), (1/100:ℚ)], ![(607/7920:ℚ), (377/880:ℚ), (49/99:ℚ), (0:ℚ)], ![(607/8000:ℚ), (3393/8000:ℚ), (49/100:ℚ), (1/100:ℚ)], ![(133/1980:ℚ), (289/660:ℚ), (49/99:ℚ), (0:ℚ)], ![(133/2000:ℚ), (867/2000:ℚ), (49/100:ℚ), (1/100:ℚ)]]
      let A : Fin 6 → Fin 3 → ℚ := ![![(769/1584:ℚ), (289/660:ℚ), (607/7920:ℚ)], ![(79713567/167772160:ℚ), (1842401379/4194304000:ℚ), (179531723/2097152000:ℚ)], ![(49/99:ℚ), (377/880:ℚ), (607/7920:ℚ)], ![(81286431/167772160:ℚ), (3606159563/8388608000:ℚ), (718126887/8388608000:ℚ)], ![(49/99:ℚ), (289/660:ℚ), (133/1980:ℚ)], ![(162544517/335544320:ℚ), (3685416163/8388608000:ℚ), (19986841/262144000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 6,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) := by
  intro x y hx hy
  refine ⟨?_,?_,?_⟩
  · obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox10100101Ray0.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj
  · obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox10101000Ray0.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj
  · obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox10100100Ray0.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj

#print axioms solution

