-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p17
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:10:05.559274+00:00
-- url     : https://prove2.me/submissions/d66c5644-9e5c-43ab-abba-c66ae47cf16c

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

namespace HlawkaExplicitHighZeroBox11001010Ray1

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(69/440:ℚ), (367/990:ℚ), (1871/3960:ℚ), (0:ℚ)],![(1871/3960:ℚ), (367/990:ℚ), (69/440:ℚ)]⟩,
  ⟨![(621/4000:ℚ), (367/1000:ℚ), (1871/4000:ℚ), (1/100:ℚ)],![(3883027647/8388608000:ℚ), (1564553393/4194304000:ℚ), (1376473567/8388608000:ℚ)]⟩,
  ⟨![(397/2640:ℚ), (2987/7920:ℚ), (1871/3960:ℚ), (0:ℚ)],![(1871/3960:ℚ), (2987/7920:ℚ), (397/2640:ℚ)]⟩,
  ⟨![(1191/8000:ℚ), (2987/8000:ℚ), (1871/4000:ℚ), (1/100:ℚ)],![(3883027557/8388608000:ℚ), (397823029/1048576000:ℚ), (1322996211/8388608000:ℚ)]⟩,
  ⟨![(41/288:ℚ), (2987/7920:ℚ), (2537/5280:ℚ), (0:ℚ)],![(2537/5280:ℚ), (2987/7920:ℚ), (41/288:ℚ)]⟩,
  ⟨![(451/3200:ℚ), (2987/8000:ℚ), (7611/16000:ℚ), (1/100:ℚ)],![(3945336203/8388608000:ℚ), (3186223767/8388608000:ℚ), (125704803/838860800:ℚ)]⟩,
  ⟨![(69/440:ℚ), (13/36:ℚ), (1909/3960:ℚ), (0:ℚ)],![(1909/3960:ℚ), (13/36:ℚ), (69/440:ℚ)]⟩,
  ⟨![(621/4000:ℚ), (143/400:ℚ), (1909/4000:ℚ), (1/100:ℚ)],![(3962718843/8388608000:ℚ), (19058847/52428800:ℚ), (1376473637/8388608000:ℚ)]⟩,
  ⟨![(1229/7920:ℚ), (13/36:ℚ), (1277/2640:ℚ), (0:ℚ)],![(1277/2640:ℚ), (13/36:ℚ), (1229/7920:ℚ)]⟩,
  ⟨![(1229/8000:ℚ), (143/400:ℚ), (3831/8000:ℚ), (1/100:ℚ)],![(3976297371/8388608000:ℚ), (609892141/1677721600:ℚ), (340712481/2097152000:ℚ)]⟩,
  ⟨![(41/288:ℚ), (5923/15840:ℚ), (1277/2640:ℚ), (0:ℚ)],![(1277/2640:ℚ), (5923/15840:ℚ), (41/288:ℚ)]⟩,
  ⟨![(451/3200:ℚ), (5923/16000:ℚ), (3831/8000:ℚ), (1/100:ℚ)],![(3971115041/8388608000:ℚ), (3160304939/8388608000:ℚ), (62859401/419430400:ℚ)]⟩
]

private def profiles : List CornerProfile := rayProfiles.map (fun p => cornerProfileOf 1 p.weights p.coefficients)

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

private def box_00000 : RayRectangle := box_0000.half false false

private def box_000000 : RayRectangle := box_00000.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.1)

private def pw1 := cornerPower qLo qHi (15843551/16777216:ℚ) (9132425781743,9132425781752) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (17710881/16777216:ℚ) (10896292289012,10896292289021) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw2,pw1]⟩

private def pw3 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw4 := cornerPower qLo qHi (3085689/4194304:ℚ) (6147693562693,6147693562716) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (4134265/4194304:ℚ) (9774073681159,9774073681163) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (4254343/4194304:ℚ) (10227826077634,10227826077638) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (13863107/16777216:ℚ) (7390453416983,7390453417001) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (15497021/16777216:ℚ) (8817869937817,8817869937827) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (18057411/16777216:ℚ) (11236128776227,11236128776239) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw7,pw8,pw9]⟩

private def pw10 := cornerPower qLo qHi (10366809/16777216:ℚ) (4662558394150,4662558394177) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (14561113/16777216:ℚ) (7988857397650,7988857397665) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (14799015/16777216:ℚ) (8196718353730,8196718353744) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw12,pw11]⟩

private def pw13 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.1)

private def pw14 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw14.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.1)

private def pw16 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.1)

private def pw17 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.1)

private def pw18 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_000000 : Fin 3 → ℚ := ![(16837/262144:ℚ), (2379155/8388608:ℚ), (-1385655/2097152:ℚ)]

private def mixed_000000 : ℚ := (4497/524288:ℚ)

private def form_000000 : CornerBilinear := cornerBilinearOf 1 shift_000000 mixed_000000

private theorem check_000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000000) (cross:=mixed_000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000000) (ps:=profiles) box_000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw16,pw17,pw18] (by decide +kernel) (gx:=gap0Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_000001 : RayRectangle := box_00000.half true true

private def box_0000010 : RayRectangle := box_000001.half false false

private def box_00000100 : RayRectangle := box_0000010.half false false

private def box_000001000 : RayRectangle := box_00000100.half true false

private def box_0000010000 : RayRectangle := box_000001000.half false false

private theorem check_0000010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000010000 :=
  adaptiveCornerCheck_omitted (r:=box_0000010000) (main:=1) ![⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(5722058739749,5722058739773),
    (8655380965571,8655380965596),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0000010001 : RayRectangle := box_000001000.half false true

private def pw19 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (24191387/33554432:ℚ) (5953797633252,5953797633276) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (32579995/33554432:ℚ) (9543644595595,9543644595601) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (33480293/33554432:ℚ) (9965002663920,9965002663924) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (25239963/33554432:ℚ) (6367979704654,6367979704677) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw19,pw3,![pw20,pw21,pw22,pw23]⟩

private def pw24 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw25 := cornerPower qLo qHi (20741253/33554432:ℚ) (4665279992259,4665279992286) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (33324165/33554432:ℚ) (9891450606478,9891450606482) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (32736123/33554432:ℚ) (9616233612786,9616233612792) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (21789829/33554432:ℚ) (5044588676819,5044588676845) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw19,pw24,![pw25,pw26,pw27,pw28]⟩

private def pw29 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw30 := cornerPower qLo qHi (23697297/33554432:ℚ) (5762218235883,5762218235908) (by decide +kernel)

private def pw31 := cornerPower qLo qHi (32085905/33554432:ℚ) (9315266959166,9315266959173) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (32925807/33554432:ℚ) (9704696733347,9704696733352) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (25794449/33554432:ℚ) (6591129122632,6591129122653) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw29,pw3,![pw30,pw31,pw32,pw33]⟩

private def pw34 := cornerPower qLo qHi (10124361/16777216:ℚ) (4490915377423,4490915377450) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (16415817/16777216:ℚ) (9660739805130,9660739805135) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (16090039/16777216:ℚ) (9358637907090,9358637907097) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (11172937/16777216:ℚ) (5250139404827,5250139404853) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw29,pw24,![pw34,pw35,pw36,pw37]⟩

private def pw38 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.1)

private def pw39 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.1)

private def gap1Cap : ℚ := cornerBlendUpper qHi (-31/32:ℚ) (-15/16:ℚ) pw39.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((-31/32:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw39 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw40 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.1)

private def pw41 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.1)

private def gap2Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-5/8:ℚ) pw41.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw41 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw42 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.1)

private def shift_0000010001 : Fin 3 → ℚ := ![(309/4096:ℚ), (5240983/16777216:ℚ), (-1304653/2097152:ℚ)]

private def mixed_0000010001 : ℚ := (1559/65536:ℚ)

private def form_0000010001 : CornerBilinear := cornerBilinearOf 1 shift_0000010001 mixed_0000010001

private theorem check_0000010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000010001) (cross:=mixed_0000010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000010001) (ps:=profiles) box_0000010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt5 pt6 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw14,pw16,pw16,pw42] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private theorem check_000001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000001000 :=
  adaptiveCornerCheck_split box_000001000 false check_0000010000 check_0000010001

private def box_000001001 : RayRectangle := box_00000100.half true true

private theorem check_000001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000001001 :=
  adaptiveCornerCheck_omitted (r:=box_000001001) (main:=1) ![⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩,⟨(4376936354876,4376936354903),
    (8031758343689,8031758343724),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000100 :=
  adaptiveCornerCheck_split box_00000100 true check_000001000 check_000001001

private def box_00000101 : RayRectangle := box_0000010.half false true

private def box_000001010 : RayRectangle := box_00000101.half true false

private def pw43 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.1)

private def pw44 := cornerPower qLo qHi (22709231/33554432:ℚ) (5386090273352,5386090273377) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (31097839/33554432:ℚ) (8864720440098,8864720440109) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (31816721/33554432:ℚ) (9191706066763,9191706066771) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (26903535/33554432:ℚ) (7045922081503,7045922081523) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw43,pw3,![pw44,pw45,pw46,pw47]⟩

private def pw48 := cornerPower qLo qHi (19263969/33554432:ℚ) (4149707692410,4149707692438) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (31846881/33554432:ℚ) (9205519811084,9205519811093) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (31067679/33554432:ℚ) (8851097779524,8851097779534) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (23458273/33554432:ℚ) (5670370918710,5670370918735) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw43,pw24,![pw48,pw49,pw50,pw51]⟩

private def pw52 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.1)

private def pw53 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-7/8:ℚ) pw53.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw53 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw54 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.1)

private def pw55 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def shift_000001010 : Fin 3 → ℚ := ![(20097/262144:ℚ), (5260243/16777216:ℚ), (-40679/65536:ℚ)]

private def mixed_000001010 : ℚ := (3313/131072:ℚ)

private def form_000001010 : CornerBilinear := cornerBilinearOf 1 shift_000001010 mixed_000001010

private theorem check_000001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000001010) (cross:=mixed_000001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000001010) (ps:=profiles) box_000001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt7 pt8 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw54,pw16,pw16,pw55] (by decide +kernel) (gx:=gap3Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_000001011 : RayRectangle := box_00000101.half true true

private def box_0000010110 : RayRectangle := box_000001011.half false false

private theorem check_0000010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000010110 :=
  adaptiveCornerCheck_omitted (r:=box_0000010110) (main:=1) ![⟨(8790356821163,8790356821174),
    (9629511313651,9629511313660),
    (9440428223900,9440428223913)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩,⟨(4937128221282,4937128221309),
    (8243344026051,8243344026083),
    (7142184228789,7142184228836)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0000010111 : RayRectangle := box_000001011.half false true

private def pw56 := cornerPower qLo qHi (29/32:ℚ) (8555388077909,8555388077921) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (4939073/8388608:ℚ) (4319049337223,4319049337251) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (8084801/8388608:ℚ) (9432091478789,9432091478796) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (7905983/8388608:ℚ) (9103586786405,9103586786414) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (5725505/8388608:ℚ) (5458742378384,5458742378409) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw56,pw24,![pw57,pw58,pw59,pw60]⟩

private def pw61 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (HlawkaLower.criticalCornerPowers.1.1)

private def pw62 := cornerPower qLo qHi (4088441/8388608:ℚ) (3200974559901,3200974559929) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (8282745/8388608:ℚ) (9800719644430,9800719644434) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (7708039/8388608:ℚ) (8744983066392,8744983066403) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (4874873/8388608:ℚ) (4230407345803,4230407345831) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw56,pw61,![pw62,pw63,pw64,pw65]⟩

private def pw66 := cornerPower qLo qHi (3966087/8388608:ℚ) (3050477687397,3050477687424) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (8160391/8388608:ℚ) (9572245795429,9572245795435) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (7568249/8388608:ℚ) (8494951669828,8494951669840) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (5014663/8388608:ℚ) (4424284690983,4424284691011) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw43,pw61,![pw66,pw67,pw68,pw69]⟩

private def gap4Cap : ℚ := cornerBlendUpper qHi (-29/32:ℚ) (-7/8:ℚ) pw53.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-29/32:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw53 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw70 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.1)

private def gap5Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-1/2:ℚ) pw70.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw70 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw71 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0000010111 : Fin 3 → ℚ := ![(11625/131072:ℚ), (708127/2097152:ℚ), (-1221073/2097152:ℚ)]

private def mixed_0000010111 : ℚ := (2907/65536:ℚ)

private def form_0000010111 : CornerBilinear := cornerBilinearOf 1 shift_0000010111 mixed_0000010111

private theorem check_0000010111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000010111) (cross:=mixed_0000010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000010111) (ps:=profiles) box_0000010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt11 pt9 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw71,pw16,pw15,pw54] (by decide +kernel) (gx:=gap4Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private theorem check_000001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000001011 :=
  adaptiveCornerCheck_split box_000001011 false check_0000010110 check_0000010111

private theorem check_00000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000101 :=
  adaptiveCornerCheck_split box_00000101 true check_000001010 check_000001011

private theorem check_0000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000010 :=
  adaptiveCornerCheck_split box_0000010 false check_00000100 check_00000101

private def box_0000011 : RayRectangle := box_000001.half false true

private def pw72 := cornerPower qLo qHi (13909395/33554432:ℚ) (2476534167906,2476534167933) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (30686611/33554432:ℚ) (8679644299569,8679644299580) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (28033645/33554432:ℚ) (7520755446966,7520755446983) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (22298003/33554432:ℚ) (5232324123014,5232324123039) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw3,pw61,![pw72,pw73,pw74,pw75]⟩

private def gap6Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw14.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap7Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw70.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw70 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw76 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.1)

private def shift_0000011 : Fin 3 → ℚ := ![(183519/2097152:ℚ), (5556367/16777216:ℚ), (-2505959/4194304:ℚ)]

private def mixed_0000011 : ℚ := (5165/131072:ℚ)

private def form_0000011 : CornerBilinear := cornerBilinearOf 1 shift_0000011 mixed_0000011

private theorem check_0000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000011) (cross:=mixed_0000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000011) (ps:=profiles) box_0000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt12 pt3 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw76,pw16,pw15,pw53] (by decide +kernel) (gx:=gap6Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private theorem check_000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000001 :=
  adaptiveCornerCheck_split box_000001 false check_0000010 check_0000011

private theorem check_00000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000 :=
  adaptiveCornerCheck_split box_00000 true check_000000 check_000001

private def box_00001 : RayRectangle := box_0000.half false true

private def pw77 := cornerPower qLo qHi (23196951/33554432:ℚ) (5570580034345,5570580034370) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (27134697/33554432:ℚ) (7142117121030,7142117121049) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (39974167/33554432:ℚ) (13197873318084,13197873318111) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw61,pw0,![pw77,pw77,pw78,pw79]⟩

private def pw80 := cornerPower qLo qHi (2504419/8388608:ℚ) (1472047329068,1472047329090) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (6698723/8388608:ℚ) (7000878212277,7000878212297) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (5884189/8388608:ℚ) (5700468707409,5700468707433) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw61,pw61,![pw80,pw81,pw82,pw81]⟩

private def pw83 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (HlawkaLower.criticalCornerPowers.1.2.2.2.1)

private def gap8Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw70.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw70 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw84 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw85 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.1)

private def shift_00001 : Fin 3 → ℚ := ![(940129/4194304:ℚ), (7107267/16777216:ℚ), (-3515579/8388608:ℚ)]

private def mixed_00001 : ℚ := (79693/262144:ℚ)

private def form_00001 : CornerBilinear := cornerBilinearOf 1 shift_00001 mixed_00001

private theorem check_00001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00001) (cross:=mixed_00001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00001) (ps:=profiles) box_00001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt13 pt14 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw84,pw39,pw39,pw85] (by decide +kernel) (gx:=gap7Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_0000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_split box_0000 false check_00000 check_00001

private def box_0001 : RayRectangle := box_000.half true true

private def box_00010 : RayRectangle := box_0001.half true false

private def box_000100 : RayRectangle := box_00010.half false false

private def box_0001000 : RayRectangle := box_000100.half false false

private def box_00010000 : RayRectangle := box_0001000.half true false

private theorem check_00010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000 :=
  adaptiveCornerCheck_omitted (r:=box_00010000) (main:=1) ![⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2697513854924,2697513854951),
    (6666666666663,6666666666715),
    (5634096291049,5634096291111)⟩,⟨(3333333333331,3333333333358),
    (7596218781107,7596218781148),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010001 : RayRectangle := box_0001000.half true true

private theorem check_00010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010001 :=
  adaptiveCornerCheck_omitted (r:=box_00010001) (main:=1) ![⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1582545579396,1582545579418),
    (5634096291049,5634096291111),
    (4444444444440,4444444444509)⟩,⟨(2112786109142,2112786109167),
    (6666666666663,6666666666715),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000 :=
  adaptiveCornerCheck_split box_0001000 true check_00010000 check_00010001

private def box_0001001 : RayRectangle := box_000100.half false true

private def box_00010010 : RayRectangle := box_0001001.half true false

private def box_000100100 : RayRectangle := box_00010010.half false false

private def box_0001001000 : RayRectangle := box_000100100.half true false

private def pw86 := cornerPower qLo qHi (7/16:ℚ) (2697513854924,2697513854951) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw87 := cornerPower qLo qHi (7092555/16777216:ℚ) (2554790458493,2554790458520) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (16529739/16777216:ℚ) (9767216423561,9767216423566) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (14927541/16777216:ℚ) (8309832685363,8309832685376) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (9189707/16777216:ℚ) (3851783838627,3851783838655) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw43,pw86,![pw87,pw88,pw89,pw90]⟩

private def pw91 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw92 := cornerPower qLo qHi (14886291/33554432:ℚ) (2757822224776,2757822224803) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (31663507/33554432:ℚ) (9121650019556,9121650019564) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (29153901/33554432:ℚ) (8002633736963,8002633736978) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (21177747/33554432:ℚ) (4821845931259,4821845931286) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw91,pw61,![pw92,pw93,pw94,pw95]⟩

private def pw96 := cornerPower qLo qHi (13211589/33554432:ℚ) (2282524054638,2282524054663) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (32085957/33554432:ℚ) (9315290887009,9315290887016) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (28731451/33554432:ℚ) (7819620573025,7819620573041) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (19503045/33554432:ℚ) (4231629134865,4231629134893) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw91,pw86,![pw96,pw97,pw98,pw99]⟩

private def gap9Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-13/16:ℚ) pw55.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw55 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw100 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.1)

private def gap10Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-7/16:ℚ) pw100.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-7/16:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw100 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw101 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw102 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (HlawkaLower.criticalCornerPowers.2.2.1.1)

private def shift_0001001000 : Fin 3 → ℚ := ![(106807/1048576:ℚ), (3011447/8388608:ℚ), (-283579/524288:ℚ)]

private def mixed_0001001000 : ℚ := (567/8192:ℚ)

private def form_0001001000 : CornerBilinear := cornerBilinearOf 1 shift_0001001000 mixed_0001001000

private theorem check_0001001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001001000) (cross:=mixed_0001001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001001000) (ps:=profiles) box_0001001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt16 pt17 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw16,pw101,pw102] (by decide +kernel) (gx:=gap9Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_0001001001 : RayRectangle := box_000100100.half true true

private theorem check_0001001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001001001 :=
  adaptiveCornerCheck_omitted (r:=box_0001001001) (main:=1) ![⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2398568731244,2398568731270),
    (6165745954114,6165745954171),
    (5634096291049,5634096291111)⟩,⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100100 :=
  adaptiveCornerCheck_split box_000100100 true check_0001001000 check_0001001001

private def box_000100101 : RayRectangle := box_00010010.half false true

private def pw103 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.1)

private def pw104 := cornerPower qLo qHi (5777205/16777216:ℚ) (1845691048934,1845691048957) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (16262965/16777216:ℚ) (9518555352760,9518555352766) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (14145739/16777216:ℚ) (7630682506074,7630682506091) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (8922933/16777216:ℚ) (3676070607344,3676070607372) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw91,pw103,![pw104,pw105,pw106,pw107]⟩

private def pw108 := cornerPower qLo qHi (10589155/33554432:ℚ) (1607349701160,1607349701183) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (31560675/33554432:ℚ) (9074741820843,9074741820852) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (27159581/33554432:ℚ) (7152500952531,7152500952551) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (18977763/33554432:ℚ) (4052416339335,4052416339363) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw3,pw103,![pw108,pw109,pw110,pw111]⟩

private def gap11Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-3/4:ℚ) pw14.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw112 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap12Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-3/8:ℚ) pw112.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw112 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw113 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.1)

private def shift_000100101 : Fin 3 → ℚ := ![(29561/262144:ℚ), (6241667/16777216:ℚ), (-270849/524288:ℚ)]

private def mixed_000100101 : ℚ := (11641/131072:ℚ)

private def form_000100101 : CornerBilinear := cornerBilinearOf 1 shift_000100101 mixed_000100101

private theorem check_000100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100101) (cross:=mixed_000100101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100101) (ps:=profiles) box_000100101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt19 pt13 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw113,pw16,pw53,pw76] (by decide +kernel) (gx:=gap11Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private theorem check_00010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010010 :=
  adaptiveCornerCheck_split box_00010010 false check_000100100 check_000100101

private def box_00010011 : RayRectangle := box_0001001.half true true

private def box_000100110 : RayRectangle := box_00010011.half false false

private theorem check_000100110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100110 :=
  adaptiveCornerCheck_omitted (r:=box_000100110) (main:=1) ![⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1582545579396,1582545579418),
    (5634096291049,5634096291111),
    (4444444444440,4444444444509)⟩,⟨(3009222285514,3009222285541),
    (7142184228789,7142184228836),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000100111 : RayRectangle := box_00010011.half false true

private def box_0001001110 : RayRectangle := box_000100111.half true false

private theorem check_0001001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001001110 :=
  adaptiveCornerCheck_omitted (r:=box_0001001110) (main:=1) ![⟨(6762016379352,6762016379372),
    (8856253776909,8856253776931),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1840611287094,1840611287117),
    (5634096291049,5634096291111),
    (5064145854069,5064145854135)⟩,⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001001111 : RayRectangle := box_000100111.half true true

private theorem check_0001001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001001111 :=
  adaptiveCornerCheck_omitted (r:=box_0001001111) (main:=1) ![⟨(6762016379352,6762016379372),
    (8856253776909,8856253776931),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1339159542896,1339159542917),
    (5064145854069,5064145854135),
    (4444444444440,4444444444509)⟩,⟨(3333333333331,3333333333358),
    (7142184228789,7142184228836),
    (6165745954114,6165745954171)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000100111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100111 :=
  adaptiveCornerCheck_split box_000100111 true check_0001001110 check_0001001111

private theorem check_00010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010011 :=
  adaptiveCornerCheck_split box_00010011 false check_000100110 check_000100111

private theorem check_0001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001001 :=
  adaptiveCornerCheck_split box_0001001 true check_00010010 check_00010011

private theorem check_000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100 :=
  adaptiveCornerCheck_split box_000100 false check_0001000 check_0001001

private def box_000101 : RayRectangle := box_00010.half false true

private def pw114 := cornerPower qLo qHi (115003/524288:ℚ) (903088727215,903088727232) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (508219/524288:ℚ) (9518595242306,9518595242313) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (409285/524288:ℚ) (6753775982866,6753775982887) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (246075/524288:ℚ) (3015337833345,3015337833373) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw3,pw83,![pw114,pw115,pw116,pw117]⟩

private def pw118 := cornerPower qLo qHi (915223/8388608:ℚ) (298543600081,298543600091) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (7206679/8388608:ℚ) (7860754602824,7860754602840) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (5376233/8388608:ℚ) (4940450062038,4940450062064) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (5109527/8388608:ℚ) (4557671178360,4557671178387) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw61,pw83,![pw118,pw119,pw120,pw121]⟩

private def pw122 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap13Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw122.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw122 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000101 : Fin 3 → ℚ := ![(687423/4194304:ℚ), (3533781/8388608:ℚ), (-888821/2097152:ℚ)]

private def mixed_000101 : ℚ := (192419/1048576:ℚ)

private def form_000101 : CornerBilinear := cornerBilinearOf 1 shift_000101 mixed_000101

private theorem check_000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000101) (cross:=mixed_000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000101) (ps:=profiles) box_000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt21 pt15 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw100,pw16,pw84,pw55] (by decide +kernel) (gx:=gap7Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private theorem check_00010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010 :=
  adaptiveCornerCheck_split box_00010 false check_000100 check_000101

private def box_00011 : RayRectangle := box_0001.half true true

private def box_000110 : RayRectangle := box_00011.half false false

private def box_0001100 : RayRectangle := box_000110.half true false

private theorem check_0001100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001100 :=
  adaptiveCornerCheck_omitted (r:=box_0001100) (main:=1) ![⟨(8092541564778,8092541564792),
    (10000000000000,10000000000000),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩,⟨(1582545579396,1582545579418),
    (6666666666663,6666666666715),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001101 : RayRectangle := box_000110.half true true

private def box_00011010 : RayRectangle := box_0001101.half false false

private theorem check_00011010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011010 :=
  adaptiveCornerCheck_omitted (r:=box_00011010) (main:=1) ![⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(123456790122,123456790128),
    (2962962962958,2962962963027),
    (0,0)⟩,⟨(370370370368,370370370380),
    (4444444444440,4444444444509),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00011011 : RayRectangle := box_0001101.half false true

private theorem check_00011011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011011 :=
  adaptiveCornerCheck_omitted (r:=box_00011011) (main:=1) ![⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(123456790122,123456790128),
    (2962962962958,2962962963027),
    (0,0)⟩,⟨(1111111111109,1111111111128),
    (5634096291049,5634096291111),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001101 :=
  adaptiveCornerCheck_split box_0001101 false check_00011010 check_00011011

private theorem check_000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000110 :=
  adaptiveCornerCheck_split box_000110 true check_0001100 check_0001101

private def box_000111 : RayRectangle := box_00011.half false true

private def box_0001110 : RayRectangle := box_000111.half true false

private def box_00011100 : RayRectangle := box_0001110.half false false

private def box_000111000 : RayRectangle := box_00011100.half false false

private theorem check_000111000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111000 :=
  adaptiveCornerCheck_omitted (r:=box_000111000) (main:=1) ![⟨(5924903518724,5924903518747),
    (8451144436577,8451144436606),
    (8031758343689,8031758343724)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩,⟨(3009222285514,3009222285541),
    (7142184228789,7142184228836),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000111001 : RayRectangle := box_00011100.half false true

private def pw123 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw124 := cornerPower qLo qHi (6421285/33554432:ℚ) (727434903498,727434903514) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (31587109/33554432:ℚ) (9086791520897,9086791520906) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (25035995/33554432:ℚ) (6286609553121,6286609553144) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (16907045/33554432:ℚ) (3374309407878,3374309407906) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw123,pw83,![pw124,pw125,pw126,pw127]⟩

private def pw128 := cornerPower qLo qHi (1689721/16777216:ℚ) (262992355958,262992355967) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (16369785/16777216:ℚ) (9617838525477,9617838525482) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (11941767/16777216:ℚ) (5834158478407,5834158478431) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (6932601/16777216:ℚ) (2464074553104,2464074553130) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw123,pw13,![pw128,pw129,pw130,pw131]⟩

private def pw132 := cornerPower qLo qHi (2745077/16777216:ℚ) (567488907860,567488907874) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (15327989/16777216:ℚ) (8665915432971,8665915432982) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (11934987/16777216:ℚ) (5828909362235,5828909362259) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (9036533/16777216:ℚ) (3750524064249,3750524064276) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw24,pw83,![pw132,pw133,pw134,pw135]⟩

private def pw136 := cornerPower qLo qHi (2509135/33554432:ℚ) (164049246360,164049246367) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (31869263/33554432:ℚ) (9215776059913,9215776059921) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (22656689/33554432:ℚ) (5366352293247,5366352293273) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (15092047/33554432:ℚ) (2818481901018,2818481901045) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw24,pw13,![pw136,pw137,pw138,pw139]⟩

private def gap14Cap : ℚ := cornerBlendUpper qHi (-11/16:ℚ) (-5/8:ℚ) pw41.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((-11/16:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw41 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw140 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap15Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw140.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw140 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw141 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def pw142 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.1)

private def shift_000111001 : Fin 3 → ℚ := ![(239093/1048576:ℚ), (4105251/8388608:ℚ), (-275627/2097152:ℚ)]

private def mixed_000111001 : ℚ := (7603/16384:ℚ)

private def form_000111001 : CornerBilinear := cornerBilinearOf 1 shift_000111001 mixed_000111001

private theorem check_000111001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000111001) (cross:=mixed_000111001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000111001) (ps:=profiles) box_000111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt24 pt25 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw141,pw16,pw14,pw142] (by decide +kernel) (gx:=gap14Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_00011100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011100 :=
  adaptiveCornerCheck_split box_00011100 false check_000111000 check_000111001

private def box_00011101 : RayRectangle := box_0001110.half false true

private def pw143 := cornerPower qLo qHi (441673/16777216:ℚ) (31359060900,31359060905) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (15121737/16777216:ℚ) (8481825247592,8481825247604) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (10044087/16777216:ℚ) (4434609759936,4434609759963) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (8830281/16777216:ℚ) (3615755357037,3615755357065) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw61,pw13,![pw143,pw144,pw145,pw146]⟩

private def pw147 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (HlawkaLower.criticalCornerPowers.2.1.1)

private def shift_00011101 : Fin 3 → ℚ := ![(168709/524288:ℚ), (1149219/2097152:ℚ), (66749/1048576:ℚ)]

private def mixed_00011101 : ℚ := (203473/262144:ℚ)

private def form_00011101 : CornerBilinear := cornerBilinearOf 1 shift_00011101 mixed_00011101

private theorem check_00011101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011101) (cross:=mixed_00011101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011101) (ps:=profiles) box_00011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt26 pt22 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw147,pw15,pw54,pw41] (by decide +kernel) (gx:=gap5Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_0001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001110 :=
  adaptiveCornerCheck_split box_0001110 false check_00011100 check_00011101

private def box_0001111 : RayRectangle := box_000111.half true true

private def box_00011110 : RayRectangle := box_0001111.half false false

private theorem check_00011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011110 :=
  adaptiveCornerCheck_omitted (r:=box_00011110) (main:=1) ![⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(123456790122,123456790128),
    (2962962962958,2962962963027),
    (0,0)⟩,⟨(2112786109142,2112786109167),
    (6666666666663,6666666666715),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00011111 : RayRectangle := box_0001111.half false true

private def box_000111110 : RayRectangle := box_00011111.half true false

private def pw148 := cornerPower qLo qHi (1163687/33554432:ℚ) (48539077374,48539077379) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (32620967/33554432:ℚ) (9562674170408,9562674170414) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (21904985/33554432:ℚ) (5086908884610,5086908884636) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (13746599/33554432:ℚ) (2430750862099,2430750862126) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw24,pw40,![pw148,pw149,pw150,pw151]⟩

private def pw152 := cornerPower qLo qHi (4665/8388608:ℚ) (69375067,69375070) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (7859655/8388608:ℚ) (9019180727609,9019180727618) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (4723257/8388608:ℚ) (4023775681463,4023775681491) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (4189639/8388608:ℚ) (3327459141057,3327459141085) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw61,pw40,![pw152,pw153,pw154,pw155]⟩

private def pw156 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.1)

private def gap16Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw156.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw156 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw157 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (HlawkaLower.criticalCornerPowers.2.1.2.1)

private def pw158 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_000111110 : Fin 3 → ℚ := ![(1358247/2097152:ℚ), (6450465/8388608:ℚ), (960169/524288:ℚ)]

private def mixed_000111110 : ℚ := (221721/65536:ℚ)

private def form_000111110 : CornerBilinear := cornerBilinearOf 1 shift_000111110 mixed_000111110

private theorem check_000111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000111110) (cross:=mixed_000111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000111110) (ps:=profiles) box_000111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt28 pt27 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw157,pw16,pw76,pw158] (by decide +kernel) (gx:=gap5Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_000111111 : RayRectangle := box_00011111.half true true

private theorem check_000111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111111 :=
  adaptiveCornerCheck_omitted (r:=box_000111111) (main:=1) ![⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(41152263373,41152263377),
    (1975308641971,1975308642033),
    (0,0)⟩,⟨(3009222285514,3009222285541),
    (7142184228789,7142184228836),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011111 :=
  adaptiveCornerCheck_split box_00011111 true check_000111110 check_000111111

private theorem check_0001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001111 :=
  adaptiveCornerCheck_split box_0001111 false check_00011110 check_00011111

private theorem check_000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111 :=
  adaptiveCornerCheck_split box_000111 true check_0001110 check_0001111

private theorem check_00011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011 :=
  adaptiveCornerCheck_split box_00011 false check_000110 check_000111

private theorem check_0001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001 :=
  adaptiveCornerCheck_split box_0001 true check_00010 check_00011

private theorem check_000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_split box_000 true check_0000 check_0001

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half true false

private def box_00100 : RayRectangle := box_0010.half true false

private def box_001000 : RayRectangle := box_00100.half false false

private def box_0010000 : RayRectangle := box_001000.half true false

private def pw159 := cornerPower qLo qHi (0:ℚ) (0,0) (HlawkaLower.criticalCornerPowers.1.2.2.1)

private def pw160 := cornerPower qLo qHi (228091/2097152:ℚ) (297066816567,297066816577) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (2325243/2097152:ℚ) (11777883134602,11777883134618) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (1869061/2097152:ℚ) (8331854520455,8331854520468) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw0,pw159,![pw160,pw161,pw162,pw160]⟩

private def pw163 := cornerPower qLo qHi (474813/16777216:ℚ) (35169431155,35169431160) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (19349181/16777216:ℚ) (12536515525464,12536515525486) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (14205251/16777216:ℚ) (7681626739936,7681626739953) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw163,pw164,pw165,pw163]⟩

private def pw166 := cornerPower qLo qHi (544721/33554432:ℚ) (14574360487,14574360491) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (34099153/33554432:ℚ) (10258521007759,10258521007764) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (24621103/33554432:ℚ) (6122289454848,6122289454871) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (8933329/33554432:ℚ) (1227620409063,1227620409084) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw3,pw159,![pw166,pw167,pw168,pw169]⟩

private def pw170 := cornerPower qLo qHi (1362753/33554432:ℚ) (62343298058,62343298063) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (36385983/33554432:ℚ) (11370136287922,11370136287935) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (22334273/33554432:ℚ) (5245820019453,5245820019479) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (7025855/33554432:ℚ) (838938432139,838938432156) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw170,pw171,pw172,pw173]⟩

private def gap17Cap : ℚ := 4*(pw40.cert.values.hi)

private theorem gap17 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_uniform pw40 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw174 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw175 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def shift_0010000 : Fin 3 → ℚ := ![(1089569/4194304:ℚ), (2001933/4194304:ℚ), (1283373/1048576:ℚ)]

private def mixed_0010000 : ℚ := (198089/131072:ℚ)

private def form_0010000 : CornerBilinear := cornerBilinearOf 1 shift_0010000 mixed_0010000

private theorem check_0010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010000) (cross:=mixed_0010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010000) (ps:=profiles) box_0010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt31 pt32 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw140,pw174,pw101,pw175] (by decide +kernel) (gx:=gap0Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_0010001 : RayRectangle := box_001000.half true true

private def pw176 := cornerPower qLo qHi (212251/8388608:ℚ) (29448842839,29448842843) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (10273509/8388608:ℚ) (13788674325440,13788674325473) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (6503707/8388608:ℚ) (6680604878508,6680604878529) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw0,pw83,![pw176,pw177,pw178,pw176]⟩

private def pw179 := cornerPower qLo qHi (4220491/33554432:ℚ) (374042117205,374042117216) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (37722549/33554432:ℚ) (12039186705473,12039186705491) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (20997707/33554432:ℚ) (4757036370580,4757036370607) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (4168117/33554432:ℚ) (366712009068,366712009079) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw3,pw83,![pw179,pw180,pw181,pw182]⟩

private def gap18Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw140.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw140 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw183 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (HlawkaLower.criticalCornerPowers.2.2.1.2.1)

private def pw184 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.1)

private def shift_0010001 : Fin 3 → ℚ := ![(2941033/4194304:ℚ), (3628097/4194304:ℚ), (-1968955/1048576:ℚ)]

private def mixed_0010001 : ℚ := (-264777/131072:ℚ)

private def form_0010001 : CornerBilinear := cornerBilinearOf 1 shift_0010001 mixed_0010001

private theorem check_0010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010001) (cross:=mixed_0010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010001) (ps:=profiles) box_0010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt34 pt33 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw183,pw184,pw53,pw141] (by decide +kernel) (gx:=gap0Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private theorem check_001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000 :=
  adaptiveCornerCheck_split box_001000 true check_0010000 check_0010001

private def box_001001 : RayRectangle := box_00100.half false true

private theorem check_001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001 :=
  adaptiveCornerCheck_omitted (r:=box_001001) (main:=1) ![⟨(4747636738191,4747636738218),
    (8451144436577,8451144436606),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(370370370368,370370370380),
    (0,0),
    (4444444444440,4444444444509)⟩,⟨(1111111111109,1111111111128),
    (6666666666663,6666666666715),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100 :=
  adaptiveCornerCheck_split box_00100 false check_001000 check_001001

private def box_00101 : RayRectangle := box_0010.half true true

private def box_001010 : RayRectangle := box_00101.half false false

private def pw185 := cornerPower qLo qHi (6591807/33554432:ℚ) (758289478808,758289478824) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (43739841/33554432:ℚ) (15222026252350,15222026252396) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (23369023/33554432:ℚ) (5636215560112,5636215560136) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw0,pw61,![pw185,pw186,pw187,pw185]⟩

private def pw188 := cornerPower qLo qHi (5325239/16777216:ℚ) (1622128047764,1622128047786) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (19840585/16777216:ℚ) (13044879559196,13044879559222) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (9519543/16777216:ℚ) (4073190404854,4073190404882) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (1130935/16777216:ℚ) (139175103873,139175103880) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw3,pw61,![pw188,pw189,pw190,pw191]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw122.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw122 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw192 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw193 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.1)

private def shift_001010 : Fin 3 → ℚ := ![(1510001/4194304:ℚ), (10933803/16777216:ℚ), (-4297235/4194304:ℚ)]

private def mixed_001010 : ℚ := (-42949/65536:ℚ)

private def form_001010 : CornerBilinear := cornerBilinearOf 1 shift_001010 mixed_001010

private theorem check_001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001010) (cross:=mixed_001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001010) (ps:=profiles) box_001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt36 pt35 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw192,pw193,pw42,pw141] (by decide +kernel) (gx:=gap0Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_001011 : RayRectangle := box_00101.half false true

private theorem check_001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001011 :=
  adaptiveCornerCheck_omitted (r:=box_001011) (main:=1) ![⟨(4747636738191,4747636738218),
    (8451144436577,8451144436606),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(0,0),
    (4444444444440,4444444444509),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00101 :=
  adaptiveCornerCheck_split box_00101 false check_001010 check_001011

private theorem check_0010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_split box_0010 true check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half true true

private def pw194 := cornerPower qLo qHi (9993719/16777216:ℚ) (4399414777855,4399414777883) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (23560713/16777216:ℚ) (17129003377616,17129003377681) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw194,pw195,pw194,pw194]⟩

private def pw196 := cornerPower qLo qHi (7495289/16777216:ℚ) (2788506581890,2788506581917) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (17670535/16777216:ℚ) (10856976363403,10856976363412) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (893319/16777216:ℚ) (95766175409,95766175415) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw61,pw61,![pw196,pw197,pw196,pw198]⟩

private def pw199 := cornerPower qLo qHi (919935/1048576:ℚ) (8126552394482,8126552394497) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (1177217/1048576:ℚ) (12013093162278,12013093162296) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (395647/1048576:ℚ) (2133526274997,2133526275022) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw61,pw0,![pw199,pw200,pw201,pw201]⟩

private def gap20Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw70.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw70 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw202 := cornerPower (2-qHi) (2-qLo) (32/45:ℚ) (8680575036273,8680575036307) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.1)

private def shift_0011 : Fin 3 → ℚ := ![(260387/2097152:ℚ), (1110865/2097152:ℚ), (-7110445/8388608:ℚ)]

private def mixed_0011 : ℚ := (-1051711/4194304:ℚ)

private def form_0011 : CornerBilinear := cornerBilinearOf 1 shift_0011 mixed_0011

private theorem check_0011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011) (cross:=mixed_0011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011) (ps:=profiles) box_0011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt38 pt39 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw202,pw54,pw41] (by decide +kernel) (gx:=gap8Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001 :=
  adaptiveCornerCheck_split box_001 true check_0010 check_0011

private theorem check_00 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_split box_00 true check_000 check_001

private def box_01 : RayRectangle := box_0.half false true

private def box_010 : RayRectangle := box_01.half true false

private def box_0100 : RayRectangle := box_010.half false false

private def box_01000 : RayRectangle := box_0100.half true false

private def pw203 := cornerPower qLo qHi (19244095/33554432:ℚ) (4142924331440,4142924331468) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (22698945/33554432:ℚ) (5382224119167,5382224119193) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (44409919/33554432:ℚ) (15593285373168,15593285373217) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw83,pw0,![pw203,pw203,pw204,pw205]⟩

private def pw206 := cornerPower qLo qHi (5761783/33554432:ℚ) (612629349819,612629349833) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (22538999/33554432:ℚ) (5322237881373,5322237881398) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (19404041/33554432:ℚ) (4197632873148,4197632873175) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (30927607/33554432:ℚ) (8787931511705,8787931511716) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw83,pw61,![pw206,pw207,pw208,pw209]⟩

private def pw210 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def shift_01000 : Fin 3 → ℚ := ![(-182313/2097152:ℚ), (4497757/16777216:ℚ), (-5396741/8388608:ℚ)]

private def mixed_01000 : ℚ := (-303037/2097152:ℚ)

private def form_01000 : CornerBilinear := cornerBilinearOf 1 shift_01000 mixed_01000

private theorem check_01000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01000) (cross:=mixed_01000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01000) (ps:=profiles) box_01000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt15 pt41 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw54,pw55,pw55,pw210] (by decide +kernel) (gx:=gap13Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private def box_01001 : RayRectangle := box_0100.half true true

private def box_010010 : RayRectangle := box_01001.half true false

private def pw211 := cornerPower qLo qHi (137081/33554432:ℚ) (1636383011,1636383014) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (25302905/33554432:ℚ) (6393167434412,6393167434434) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (16640135/33554432:ℚ) (3290269288288,3290269288316) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw83,pw83,![pw211,pw212,pw213,pw212]⟩

private def pw214 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (HlawkaLower.criticalCornerPowers.2.1.2.2.1)

private def shift_010010 : Fin 3 → ℚ := ![(1402575/4194304:ℚ), (4248933/8388608:ℚ), (-174579/1048576:ℚ)]

private def mixed_010010 : ℚ := (366041/524288:ℚ)

private def form_010010 : CornerBilinear := cornerBilinearOf 1 shift_010010 mixed_010010

private theorem check_010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010010) (cross:=mixed_010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010010) (ps:=profiles) box_010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt22 pt42 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw214,pw53,pw54,pw39] (by decide +kernel) (gx:=gap13Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_010011 : RayRectangle := box_01001.half true true

private def pw215 := cornerPower qLo qHi (65353/2097152:ℚ) (40970281177,40970281182) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (2031799/2097152:ℚ) (9510603722869,9510603722875) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (1113929/2097152:ℚ) (3668563596831,3668563596859) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (983223/2097152:ℚ) (3010110211581,3010110211608) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw61,pw159,![pw215,pw216,pw217,pw218]⟩

private def pw219 := cornerPower qLo qHi (4801985/33554432:ℚ) (458954941434,458954941447) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (28752447/33554432:ℚ) (7828679494222,7828679494238) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (13190593/33554432:ℚ) (2276777415765,2276777415790) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (20363839/33554432:ℚ) (4531449118366,4531449118393) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw83,pw159,![pw219,pw220,pw221,pw222]⟩

private def gap21Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap21 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_010011 : Fin 3 → ℚ := ![(437967/4194304:ℚ), (4109447/8388608:ℚ), (-122161/524288:ℚ)]

private def mixed_010011 : ℚ := (-116263/524288:ℚ)

private def form_010011 : CornerBilinear := cornerBilinearOf 1 shift_010011 mixed_010011

private theorem check_010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010011) (cross:=mixed_010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010011) (ps:=profiles) box_010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt44 pt43 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw183,pw16,pw102,pw42] (by decide +kernel) (gx:=gap13Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_01001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01001 :=
  adaptiveCornerCheck_split box_01001 true check_010010 check_010011

private theorem check_0100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0100 :=
  adaptiveCornerCheck_split box_0100 true check_01000 check_01001

private def box_0101 : RayRectangle := box_010.half false true

private def pw223 := cornerPower qLo qHi (7651763/16777216:ℚ) (2881334929422,2881334929449) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (9125453/16777216:ℚ) (3809185810975,3809185811002) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (24428979/16777216:ℚ) (18140229271865,18140229271941) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw159,pw0,![pw223,pw223,pw224,pw225]⟩

private def pw226 := cornerPower qLo qHi (4752849/16777216:ℚ) (1354601718987,1354601719008) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (12024367/16777216:ℚ) (5898247781392,5898247781416) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw159,pw159,![pw226,pw227,pw226,pw227]⟩

private def gap22Cap : ℚ := 4*(pw61.cert.values.hi)

private theorem gap22 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_uniform pw61 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw228 := cornerPower (2-qHi) (2-qLo) (32/47:ℚ) (8525313722457,8525313722495) (by decide +kernel)

private def shift_0101 : Fin 3 → ℚ := ![(-509409/4194304:ℚ), (3635759/8388608:ℚ), (-1004001/2097152:ℚ)]

private def mixed_0101 : ℚ := (-95393/524288:ℚ)

private def form_0101 : CornerBilinear := cornerBilinearOf 1 shift_0101 mixed_0101

private theorem check_0101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101) (cross:=mixed_0101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101) (ps:=profiles) box_0101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt45 pt46 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw71,pw53,pw76,pw228] (by decide +kernel) (gx:=gap21Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private theorem check_010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_split box_010 false check_0100 check_0101

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def box_011000 : RayRectangle := box_01100.half true false

private def box_0110000 : RayRectangle := box_011000.half true false

private def box_01100000 : RayRectangle := box_0110000.half false false

private def box_011000000 : RayRectangle := box_01100000.half true false

private theorem check_011000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000000 :=
  adaptiveCornerCheck_omitted (r:=box_011000000) (main:=1) ![⟨(2697513854924,2697513854951),
    (6666666666663,6666666666715),
    (5634096291049,5634096291111)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(41152263373,41152263377),
    (0,0),
    (1975308641971,1975308642033)⟩,⟨(3669518874201,3669518874229),
    (7596218781107,7596218781148),
    (6165745954114,6165745954171)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_011000001 : RayRectangle := box_01100000.half true true

private theorem check_011000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000001 :=
  adaptiveCornerCheck_omitted (r:=box_011000001) (main:=1) ![⟨(2697513854924,2697513854951),
    (6666666666663,6666666666715),
    (5634096291049,5634096291111)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(3009222285514,3009222285541),
    (7142184228789,7142184228836),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100000 :=
  adaptiveCornerCheck_split box_01100000 true check_011000000 check_011000001

private def box_01100001 : RayRectangle := box_0110000.half false true

private def pw229 := cornerPower qLo qHi (2813639/33554432:ℚ) (196705799142,196705799150) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (30740793/33554432:ℚ) (8703946812869,8703946812880) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (15396551/33554432:ℚ) (2909144335024,2909144335051) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (18157881/33554432:ℚ) (3778458962298,3778458962326) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw103,pw159,![pw229,pw230,pw231,pw232]⟩

private def pw233 := cornerPower qLo qHi (2961557/16777216:ℚ) (640039181533,640039181548) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (15912811/16777216:ℚ) (9195782065435,9195782065443) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (7155861/16777216:ℚ) (2591027049786,2591027049813) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (7524203/16777216:ℚ) (2805575261600,2805575261627) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw103,pw13,![pw233,pw234,pw235,pw236]⟩

private def pw237 := cornerPower qLo qHi (8078239/33554432:ℚ) (1046662293535,1046662293554) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (29670497/33554432:ℚ) (8228549132481,8228549132495) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (12272543/33554432:ℚ) (2030785638860,2030785638885) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (17087585/33554432:ℚ) (3431597178378,3431597178406) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw83,pw13,![pw237,pw238,pw239,pw240]⟩

private def gap23Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-1/4:ℚ) pw122.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw122 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01100001 : Fin 3 → ℚ := ![(54403/1048576:ℚ), (7998539/16777216:ℚ), (-378165/524288:ℚ)]

private def mixed_01100001 : ℚ := (-166779/262144:ℚ)

private def form_01100001 : CornerBilinear := cornerBilinearOf 1 shift_01100001 mixed_01100001

private theorem check_01100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100001) (cross:=mixed_01100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100001) (ps:=profiles) box_01100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt49 pt45 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw122,pw15,pw113,pw41] (by decide +kernel) (gx:=gap23Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private theorem check_0110000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110000 :=
  adaptiveCornerCheck_split box_0110000 false check_01100000 check_01100001

private def box_0110001 : RayRectangle := box_011000.half true true

private theorem check_0110001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110001 :=
  adaptiveCornerCheck_omitted (r:=box_0110001) (main:=1) ![⟨(2112786109142,2112786109167),
    (6666666666663,6666666666715),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(2697513854924,2697513854951),
    (7596218781107,7596218781148),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_011000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000 :=
  adaptiveCornerCheck_split box_011000 true check_0110000 check_0110001

private def box_011001 : RayRectangle := box_01100.half true true

private theorem check_011001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011001 :=
  adaptiveCornerCheck_omitted (r:=box_011001) (main:=1) ![⟨(2112786109142,2112786109167),
    (6666666666663,6666666666715),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(1111111111109,1111111111128),
    (6666666666663,6666666666715),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_split box_01100 true check_011000 check_011001

private def box_01101 : RayRectangle := box_0110.half true true

private theorem check_01101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01101 :=
  adaptiveCornerCheck_omitted (r:=box_01101) (main:=1) ![⟨(2112786109142,2112786109167),
    (6666666666663,6666666666715),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(370370370368,370370370380),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_split box_0110 true check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half false true

private def box_01110 : RayRectangle := box_0111.half true false

private def box_011100 : RayRectangle := box_01110.half false false

private def box_0111000 : RayRectangle := box_011100.half true false

private def pw241 := cornerPower qLo qHi (11484627/33554432:ℚ) (1828054590438,1828054590462) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (30458413/33554432:ℚ) (8577565107121,8577565107133) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (13681197/33554432:ℚ) (2412446691714,2412446691740) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw83,pw83,![pw241,pw242,pw241,pw243]⟩

private def pw244 := cornerPower qLo qHi (866997/4194304:ℚ) (821992040916,821992040933) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (3327307/4194304:ℚ) (6927954506830,6927954506850) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (1391285/4194304:ℚ) (1739468407839,1739468407862) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (2803019/4194304:ℚ) (5279318829380,5279318829406) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw13,pw159,![pw244,pw245,pw246,pw247]⟩

private def pw248 := cornerPower qLo qHi (6912635/16777216:ℚ) (2452836228599,2452836228625) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (14058885/16777216:ℚ) (7556557408297,7556557408314) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (4815483/16777216:ℚ) (1383004079514,1383004079536) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (7767429/16777216:ℚ) (2950672535876,2950672535903) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw13,pw83,![pw248,pw249,pw250,pw251]⟩

private def gap24Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap24 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw252 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def shift_0111000 : Fin 3 → ℚ := ![(-36839/2097152:ℚ), (7707249/16777216:ℚ), (-1450821/2097152:ℚ)]

private def mixed_0111000 : ℚ := (-51663/131072:ℚ)

private def form_0111000 : CornerBilinear := cornerBilinearOf 1 shift_0111000 mixed_0111000

private theorem check_0111000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111000) (cross:=mixed_0111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111000) (ps:=profiles) box_0111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt51 pt52 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw100,pw39,pw252,pw76] (by decide +kernel) (gx:=gap15Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_0111001 : RayRectangle := box_011100.half true true

private theorem check_0111001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0111001 :=
  adaptiveCornerCheck_omitted (r:=box_0111001) (main:=1) ![⟨(704262036380,704262036395),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(2697513854924,2697513854951),
    (7596218781107,7596218781148),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_011100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011100 :=
  adaptiveCornerCheck_split box_011100 true check_0111000 check_0111001

private def box_011101 : RayRectangle := box_01110.half false true

private def pw253 := cornerPower qLo qHi (10497839/16777216:ℚ) (4756307830642,4756307830669) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (14667985/16777216:ℚ) (8081990351022,8081990351037) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (4206383/16777216:ℚ) (1116187011226,1116187011245) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (4182225/16777216:ℚ) (1106043754709,1106043754728) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw13,pw61,![pw253,pw254,pw255,pw256]⟩

private def pw257 := cornerPower qLo qHi (5887149/8388608:ℚ) (5705014384101,5705014384125) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (6695763/8388608:ℚ) (6995975740859,6995975740879) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (1692845/8388608:ℚ) (791290272839,791290272856) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (2501459/8388608:ℚ) (1469290719204,1469290719226) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw159,pw61,![pw257,pw258,pw259,pw260]⟩

private def gap25Cap : ℚ := 4*(pw40.cert.values.hi)

private theorem gap25 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_uniform pw40 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap26Cap : ℚ := 4*(pw83.cert.values.hi)

private theorem gap26 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_uniform pw83 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_011101 : Fin 3 → ℚ := ![(-236285/1048576:ℚ), (3635759/8388608:ℚ), (-2827145/4194304:ℚ)]

private def mixed_011101 : ℚ := (4201/262144:ℚ)

private def form_011101 : CornerBilinear := cornerBilinearOf 1 shift_011101 mixed_011101

private theorem check_011101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011101) (cross:=mixed_011101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011101) (ps:=profiles) box_011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt52 pt54 pt47 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw54,pw53,pw192,pw54] (by decide +kernel) (gx:=gap25Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private theorem check_01110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01110 :=
  adaptiveCornerCheck_split box_01110 false check_011100 check_011101

private def box_01111 : RayRectangle := box_0111.half true true

private theorem check_01111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01111 :=
  adaptiveCornerCheck_omitted (r:=box_01111) (main:=1) ![⟨(370370370368,370370370380),
    (4444444444440,4444444444509),
    (0,0)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(370370370368,370370370380),
    (6666666666663,6666666666715),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_split box_0111 true check_01110 check_01111

private theorem check_011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 false check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 true check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def box_10 : RayRectangle := box_1.half false false

private def box_100 : RayRectangle := box_10.half true false

private def pw261 := cornerPower qLo qHi (7475181/33554432:ℚ) (925552996285,925552996303) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (9302035/33554432:ℚ) (1308890744289,1308890744310) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (57806829/33554432:ℚ) (23681789200418,23681789200558) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw61,pw0,![pw261,pw261,pw262,pw263]⟩

private def pw264 := cornerPower qLo qHi (19543113/33554432:ℚ) (4245416543330,4245416543357) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (14011319/33554432:ℚ) (2505358575268,2505358575294) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (2765897/33554432:ℚ) (191441960440,191441960448) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (30788535/33554432:ℚ) (8725381539444,8725381539455) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw61,pw159,![pw264,pw265,pw266,pw267]⟩

private def pw268 := cornerPower (2-qHi) (2-qLo) (4/7:ℚ) (7927387655248,7927387655298) (by decide +kernel)

private def shift_100 : Fin 3 → ℚ := ![(-1648807/8388608:ℚ), (3635759/8388608:ℚ), (-1004001/2097152:ℚ)]

private def mixed_100 : ℚ := (-1104535/4194304:ℚ)

private def form_100 : CornerBilinear := cornerBilinearOf 1 shift_100 mixed_100

private theorem check_100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100) (cross:=mixed_100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100) (ps:=profiles) box_100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt47 pt56 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw71,pw54,pw142,pw268] (by decide +kernel) (gx:=gap26Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private def box_101 : RayRectangle := box_10.half true true

private def box_1010 : RayRectangle := box_101.half false false

private def box_10100 : RayRectangle := box_1010.half true false

private def pw269 := cornerPower qLo qHi (7152569/16777216:ℚ) (2589138056452,2589138056478) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (9624647/16777216:ℚ) (4144698449970,4144698449998) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (2958265/16777216:ℚ) (638911921673,638911921688) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (13818951/16777216:ℚ) (7353178707178,7353178707196) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw83,pw159,![pw269,pw270,pw271,pw272]⟩

private def pw273 := cornerPower qLo qHi (7230275/8388608:ℚ) (7901586724732,7901586724747) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (5352637/8388608:ℚ) (4906126874300,4906126874327) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (938819/8388608:ℚ) (310834659335,310834659345) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (3255485/8388608:ℚ) (2230811144215,2230811144241) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw83,pw61,![pw273,pw274,pw275,pw276]⟩

private def shift_10100 : Fin 3 → ℚ := ![(-37821/262144:ℚ), (3635759/8388608:ℚ), (-2827145/4194304:ℚ)]

private def mixed_10100 : ℚ := (-71633/262144:ℚ)

private def form_10100 : CornerBilinear := cornerBilinearOf 1 shift_10100 mixed_10100

private theorem check_10100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10100) (cross:=mixed_10100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10100) (ps:=profiles) box_10100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt55 pt58 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw53,pw55,pw214,pw84] (by decide +kernel) (gx:=gap24Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private def box_10101 : RayRectangle := box_1010.half true true

private theorem check_10101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10101 :=
  adaptiveCornerCheck_omitted (r:=box_10101) (main:=1) ![⟨(370370370368,370370370380),
    (0,0),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (8451144436577,8451144436606),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1010 :=
  adaptiveCornerCheck_split box_1010 true check_10100 check_10101

private def box_1011 : RayRectangle := box_101.half false true

private def pw277 := cornerPower qLo qHi (22173881/16777216:ℚ) (15558708252316,15558708252366) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (11380551/16777216:ℚ) (5405602406991,5405602407016) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (1202361/16777216:ℚ) (153361792555,153361792562) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw83,pw0,![pw277,pw278,pw279,pw279]⟩

private def pw280 := cornerPower qLo qHi (50755841/33554432:ℚ) (19269703690201,19269703690289) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (16353023/33554432:ℚ) (3200744682679,3200744682707) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (424193/33554432:ℚ) (9804958187,9804958191) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw61,pw0,![pw280,pw281,pw282,pw282]⟩

private def gap27Cap : ℚ := 4*(pw61.cert.values.hi)

private theorem gap27 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_uniform pw61 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw283 := cornerPower (2-qHi) (2-qLo) (32/49:ℚ) (8379130004937,8379130004978) (by decide +kernel)

private def shift_1011 : Fin 3 → ℚ := ![(-1043671/4194304:ℚ), (7710053/16777216:ℚ), (-1511913/2097152:ℚ)]

private def mixed_1011 : ℚ := (-146263/524288:ℚ)

private def form_1011 : CornerBilinear := cornerBilinearOf 1 shift_1011 mixed_1011

private theorem check_1011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1011) (cross:=mixed_1011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1011) (ps:=profiles) box_1011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt58 pt60 pt57 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw283,pw76,pw147,pw39] (by decide +kernel) (gx:=gap19Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private theorem check_101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_101 :=
  adaptiveCornerCheck_split box_101 false check_1010 check_1011

private theorem check_10 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10 :=
  adaptiveCornerCheck_split box_10 true check_100 check_101

private def box_11 : RayRectangle := box_1.half false true

private def pw284 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw285 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pt62 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw284,pw284,pw284,pw285]⟩

private def pw286 := cornerPower qLo qHi (63526931/33554432:ℚ) (27501998785476,27501998785666) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (3581933/33554432:ℚ) (288402505129,288402505139) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw286,pw287,pw287,pw287]⟩

private def gap28Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap28 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw288 := cornerPower (2-qHi) (2-qLo) (32/61:ℚ) (7650940999994,7650941000050) (HlawkaLower.criticalCornerPowers.2.2.2.2.2.1.2.2.2.2.2.1)

private def pw289 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_11 : Fin 3 → ℚ := ![(-873765/4194304:ℚ), (82391/262144:ℚ), (-9703343/16777216:ℚ)]

private def mixed_11 : ℚ := (-329369/1048576:ℚ)

private def form_11 : CornerBilinear := cornerBilinearOf 1 shift_11 mixed_11

private theorem check_11 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11) (cross:=mixed_11)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11) (ps:=profiles) box_11 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt56 pt61 pt62 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw288,pw70,pw175,pw289] (by decide +kernel) (gx:=gap20Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private theorem check_1 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_split box_1 false check_10 check_11

private theorem check_root : AdaptiveCornerCheck 1 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 12 → Fin 4 → ℚ := ![![(69/440:ℚ), (367/990:ℚ), (1871/3960:ℚ), (0:ℚ)], ![(621/4000:ℚ), (367/1000:ℚ), (1871/4000:ℚ), (1/100:ℚ)], ![(397/2640:ℚ), (2987/7920:ℚ), (1871/3960:ℚ), (0:ℚ)], ![(1191/8000:ℚ), (2987/8000:ℚ), (1871/4000:ℚ), (1/100:ℚ)], ![(41/288:ℚ), (2987/7920:ℚ), (2537/5280:ℚ), (0:ℚ)], ![(451/3200:ℚ), (2987/8000:ℚ), (7611/16000:ℚ), (1/100:ℚ)], ![(69/440:ℚ), (13/36:ℚ), (1909/3960:ℚ), (0:ℚ)], ![(621/4000:ℚ), (143/400:ℚ), (1909/4000:ℚ), (1/100:ℚ)], ![(1229/7920:ℚ), (13/36:ℚ), (1277/2640:ℚ), (0:ℚ)], ![(1229/8000:ℚ), (143/400:ℚ), (3831/8000:ℚ), (1/100:ℚ)], ![(41/288:ℚ), (5923/15840:ℚ), (1277/2640:ℚ), (0:ℚ)], ![(451/3200:ℚ), (5923/16000:ℚ), (3831/8000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 12 → Fin 3 → ℚ := ![![(1871/3960:ℚ), (367/990:ℚ), (69/440:ℚ)], ![(3883027647/8388608000:ℚ), (1564553393/4194304000:ℚ), (1376473567/8388608000:ℚ)], ![(1871/3960:ℚ), (2987/7920:ℚ), (397/2640:ℚ)], ![(3883027557/8388608000:ℚ), (397823029/1048576000:ℚ), (1322996211/8388608000:ℚ)], ![(2537/5280:ℚ), (2987/7920:ℚ), (41/288:ℚ)], ![(3945336203/8388608000:ℚ), (3186223767/8388608000:ℚ), (125704803/838860800:ℚ)], ![(1909/3960:ℚ), (13/36:ℚ), (69/440:ℚ)], ![(3962718843/8388608000:ℚ), (19058847/52428800:ℚ), (1376473637/8388608000:ℚ)], ![(1277/2640:ℚ), (13/36:ℚ), (1229/7920:ℚ)], ![(3976297371/8388608000:ℚ), (609892141/1677721600:ℚ), (340712481/2097152000:ℚ)], ![(1277/2640:ℚ), (5923/15840:ℚ), (41/288:ℚ)], ![(3971115041/8388608000:ℚ), (3160304939/8388608000:ℚ), (62859401/419430400:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 12, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 1 x y) h := by
  have hX : box_root.horizontal.Contains x := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hx
  have hY : box_root.vertical.Contains y := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hy
  obtain ⟨h,H⟩ := check_root x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaExplicitHighZeroBox11001010Ray1
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaExplicitHighZeroBox11001100Ray1

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(2179/15840:ℚ), (2059/5280:ℚ), (1871/3960:ℚ), (0:ℚ)],![(1871/3960:ℚ), (2059/5280:ℚ), (2179/15840:ℚ)]⟩,
  ⟨![(2179/16000:ℚ), (6177/16000:ℚ), (1871/4000:ℚ), (1/100:ℚ)],![(1937395441/4194304000:ℚ), (3295396141/8388608000:ℚ), (1218420977/8388608000:ℚ)]⟩,
  ⟨![(133/990:ℚ), (173/440:ℚ), (1871/3960:ℚ), (0:ℚ)],![(1871/3960:ℚ), (173/440:ℚ), (133/990:ℚ)]⟩,
  ⟨![(133/1000:ℚ), (1557/4000:ℚ), (1871/4000:ℚ), (1/100:ℚ)],![(3876110747/8388608000:ℚ), (3320356039/8388608000:ℚ), (596070607/4194304000:ℚ)]⟩,
  ⟨![(247/1980:ℚ), (173/440:ℚ), (1909/3960:ℚ), (0:ℚ)],![(1909/3960:ℚ), (173/440:ℚ), (247/1980:ℚ)]⟩,
  ⟨![(247/2000:ℚ), (1557/4000:ℚ), (1909/4000:ℚ), (1/100:ℚ)],![(1980851259/4194304000:ℚ), (414196993/1048576000:ℚ), (556664769/4194304000:ℚ)]⟩,
  ⟨![(2179/15840:ℚ), (5999/15840:ℚ), (1277/2640:ℚ), (0:ℚ)],![(1277/2640:ℚ), (5999/15840:ℚ), (2179/15840:ℚ)]⟩,
  ⟨![(2179/16000:ℚ), (5999/16000:ℚ), (3831/8000:ℚ), (1/100:ℚ)],![(992209529/2097152000:ℚ), (1600554811/4194304000:ℚ), (609330131/4194304000:ℚ)]⟩,
  ⟨![(247/1980:ℚ), (3101/7920:ℚ), (1277/2640:ℚ), (0:ℚ)],![(1277/2640:ℚ), (3101/7920:ℚ), (247/1980:ℚ)]⟩,
  ⟨![(247/2000:ℚ), (3101/8000:ℚ), (3831/8000:ℚ), (1/100:ℚ)],![(994005829/2097152000:ℚ), (3299242381/8388608000:ℚ), (1113342303/8388608000:ℚ)]⟩
]

private def profiles : List CornerProfile := rayProfiles.map (fun p => cornerProfileOf 1 p.weights p.coefficients)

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

private def box_00000 : RayRectangle := box_0000.half false false

private def box_000000 : RayRectangle := box_00000.half false false

private def box_0000000 : RayRectangle := box_000000.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.1)

private def pw1 := cornerPower qLo qHi (15843551/16777216:ℚ) (9132425781743,9132425781752) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (17710881/16777216:ℚ) (10896292289012,10896292289021) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw2,pw1]⟩

private def pw3 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw4 := cornerPower qLo qHi (24530761/33554432:ℚ) (6086722353355,6086722353378) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (32919369/33554432:ℚ) (9701689337014,9701689337019) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (34189495/33554432:ℚ) (10301631812823,10301631812828) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.1)

private def pw8 := cornerPower qLo qHi (14853329/16777216:ℚ) (8244449699989,8244449700003) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (16603951/16777216:ℚ) (9836809734371,9836809734375) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (16950481/16777216:ℚ) (10164179117358,10164179117362) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (22554227/33554432:ℚ) (5327938307488,5327938307514) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (30942835/33554432:ℚ) (8794790573878,8794790573888) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (31971725/33554432:ℚ) (9262781673717,9262781673725) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (26748531/33554432:ℚ) (6981689209193,6981689209213) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw11,pw12,pw13,pw14]⟩

private def pw15 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.1)

private def pw16 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-7/8:ℚ) pw16.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw17 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.1)

private def pw18 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap1Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw18.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw19 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.1)

private def pw20 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.1)

private def pw21 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.1)

private def pw22 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.1)

private def shift_0000000 : Fin 3 → ℚ := ![(33087/524288:ℚ), (2060261/8388608:ℚ), (-2930757/4194304:ℚ)]

private def mixed_0000000 : ℚ := (1955/262144:ℚ)

private def form_0000000 : CornerBilinear := cornerBilinearOf 1 shift_0000000 mixed_0000000

private theorem check_0000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000000) (cross:=mixed_0000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000000) (ps:=profiles) box_0000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw19,pw20,pw21,pw22] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_0000001 : RayRectangle := box_000000.half true true

private def box_00000010 : RayRectangle := box_0000001.half false false

private def box_000000100 : RayRectangle := box_00000010.half true false

private def box_0000001000 : RayRectangle := box_000000100.half false false

private theorem check_0000001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001000 :=
  adaptiveCornerCheck_omitted (r:=box_0000001000) (main:=1) ![⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(5722058739749,5722058739773),
    (8655380965571,8655380965596),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0000001001 : RayRectangle := box_000000100.half false true

private def pw23 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (751143/1048576:ℚ) (5893522282144,5893522282168) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (1013287/1048576:ℚ) (9471868528712,9471868528718) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (1051097/1048576:ℚ) (10038132660378,10038132660381) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (783911/1048576:ℚ) (6306184710324,6306184710347) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw23,pw3,![pw24,pw25,pw26,pw27]⟩

private def pw28 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw29 := cornerPower qLo qHi (2563267/4194304:ℚ) (4581738700966,4581738700993) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (4136131/4194304:ℚ) (9781066708934,9781066708939) (by decide +kernel)

private def pw31 := cornerPower qLo qHi (4121405/4194304:ℚ) (9725929723178,9725929723182) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (2694339/4194304:ℚ) (4958588344701,4958588344727) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw23,pw28,![pw29,pw30,pw31,pw32]⟩

private def pw33 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw34 := cornerPower qLo qHi (2942803/4194304:ℚ) (5702644629698,5702644629722) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (3991379/4194304:ℚ) (9244102729383,9244102729391) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (4135085/4194304:ℚ) (9777146488519,9777146488523) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (3204947/4194304:ℚ) (6528516153436,6528516153457) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw33,pw3,![pw34,pw35,pw36,pw37]⟩

private def pw38 := cornerPower qLo qHi (2501683/4194304:ℚ) (4408497782459,4408497782486) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (4074547/4194304:ℚ) (9551251124213,9551251124219) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (4051917/4194304:ℚ) (9467309402012,9467309402019) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (2763827/4194304:ℚ) (5162802950657,5162802950683) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw33,pw28,![pw38,pw39,pw40,pw41]⟩

private def pw42 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.1)

private def pw43 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.1)

private def gap2Cap : ℚ := cornerBlendUpper qHi (-31/32:ℚ) (-15/16:ℚ) pw43.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-31/32:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw44 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.1)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-5/8:ℚ) pw44.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw45 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.1)

private def pw46 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.1)

private def shift_0000001001 : Fin 3 → ℚ := ![(4877/65536:ℚ), (573465/2097152:ℚ), (-86713/131072:ℚ)]

private def mixed_0000001001 : ℚ := (185/8192:ℚ)

private def form_0000001001 : CornerBilinear := cornerBilinearOf 1 shift_0000001001 mixed_0000001001

private theorem check_0000001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000001001) (cross:=mixed_0000001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000001001) (ps:=profiles) box_0000001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt5 pt6 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw20,pw22,pw46] (by decide +kernel) (gx:=gap2Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private theorem check_000000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000100 :=
  adaptiveCornerCheck_split box_000000100 false check_0000001000 check_0000001001

private def box_000000101 : RayRectangle := box_00000010.half true true

private def box_0000001010 : RayRectangle := box_000000101.half false false

private theorem check_0000001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001010 :=
  adaptiveCornerCheck_omitted (r:=box_0000001010) (main:=1) ![⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩,⟨(4195786660534,4195786660562),
    (7816141442623,7816141442661),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0000001011 : RayRectangle := box_000000101.half false true

private theorem check_0000001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001011 :=
  adaptiveCornerCheck_omitted (r:=box_0000001011) (main:=1) ![⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩,⟨(4560896427484,4560896427511),
    (8031758343689,8031758343724),
    (6907329645557,6907329645606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000101 :=
  adaptiveCornerCheck_split box_000000101 false check_0000001010 check_0000001011

private theorem check_00000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010 :=
  adaptiveCornerCheck_split box_00000010 true check_000000100 check_000000101

private def box_00000011 : RayRectangle := box_0000001.half false true

private def pw47 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (HlawkaLower.criticalCornerPowers.1.1)

private def pw48 := cornerPower qLo qHi (16525837/33554432:ℚ) (3254520772678,3254520772706) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (33303053/33554432:ℚ) (9881520164201,9881520164205) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (31708659/33554432:ℚ) (9142274899749,9142274899758) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (18622989/33554432:ℚ) (3933003096974,3933003097001) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw33,pw47,![pw48,pw49,pw50,pw51]⟩

private def pw52 := cornerPower qLo qHi (15546257/33554432:ℚ) (2954104894499,2954104894526) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (32323473/33554432:ℚ) (9424820511287,9424820511294) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (30591087/33554432:ℚ) (8636859575837,8636859575849) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (19740561/33554432:ℚ) (4313599834350,4313599834377) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw7,pw47,![pw52,pw53,pw54,pw55]⟩

private def pw56 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.1)

private def gap4Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-7/8:ℚ) pw16.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw57 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.1)

private def gap5Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw57.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw57 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw58 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def shift_00000011 : Fin 3 → ℚ := ![(43115/524288:ℚ), (4834689/16777216:ℚ), (-673257/1048576:ℚ)]

private def mixed_00000011 : ℚ := (8617/262144:ℚ)

private def form_00000011 : CornerBilinear := cornerBilinearOf 1 shift_00000011 mixed_00000011

private theorem check_00000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00000011) (cross:=mixed_00000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00000011) (ps:=profiles) box_00000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt8 pt3 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw20,pw20,pw58] (by decide +kernel) (gx:=gap4Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private theorem check_0000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001 :=
  adaptiveCornerCheck_split box_0000001 false check_00000010 check_00000011

private theorem check_000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000 :=
  adaptiveCornerCheck_split box_000000 true check_0000000 check_0000001

private def box_000001 : RayRectangle := box_00000.half false true

private def pw59 := cornerPower qLo qHi (13863107/16777216:ℚ) (7390453416983,7390453417001) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (15497021/16777216:ℚ) (8817869937817,8817869937827) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (18057411/16777216:ℚ) (11236128776227,11236128776239) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw59,pw59,pw60,pw61]⟩

private def pw62 := cornerPower qLo qHi (13590191/33554432:ℚ) (2387061754239,2387061754265) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (30367407/33554432:ℚ) (8536980072807,8536980072819) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (28352849/33554432:ℚ) (7656934682388,7656934682404) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (21978799/33554432:ℚ) (5114104341195,5114104341221) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw3,pw47,![pw62,pw63,pw64,pw65]⟩

private def gap6Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw18.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw66 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (HlawkaLower.criticalCornerPowers.1.2.2.2.1)

private def gap7Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw57.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw57 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw67 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw68 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_000001 : Fin 3 → ℚ := ![(20683/262144:ℚ), (580157/2097152:ℚ), (-5601147/8388608:ℚ)]

private def mixed_000001 : ℚ := (12189/524288:ℚ)

private def form_000001 : CornerBilinear := cornerBilinearOf 1 shift_000001 mixed_000001

private theorem check_000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000001) (cross:=mixed_000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000001) (ps:=profiles) box_000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt9 pt10 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw67,pw19,pw20,pw68] (by decide +kernel) (gx:=gap6Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private theorem check_00000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000 :=
  adaptiveCornerCheck_split box_00000 false check_000000 check_000001

private def box_00001 : RayRectangle := box_0000.half false true

private def pw69 := cornerPower qLo qHi (23196951/33554432:ℚ) (5570580034345,5570580034370) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (27134697/33554432:ℚ) (7142117121030,7142117121049) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (39974167/33554432:ℚ) (13197873318084,13197873318111) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw47,pw0,![pw69,pw69,pw70,pw71]⟩

private def pw72 := cornerPower qLo qHi (4847925/16777216:ℚ) (1397800761461,1397800761483) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (13236533/16777216:ℚ) (6868074641614,6868074641634) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (11929291/16777216:ℚ) (5824500833318,5824500833342) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw47,pw47,![pw72,pw73,pw74,pw73]⟩

private def pw75 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw76 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.1)

private def shift_00001 : Fin 3 → ℚ := ![(934885/4194304:ℚ), (6453127/16777216:ℚ), (-3842649/8388608:ℚ)]

private def mixed_00001 : ℚ := (317461/1048576:ℚ)

private def form_00001 : CornerBilinear := cornerBilinearOf 1 shift_00001 mixed_00001

private theorem check_00001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00001) (cross:=mixed_00001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00001) (ps:=profiles) box_00001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt11 pt12 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw75,pw67,pw43,pw76] (by decide +kernel) (gx:=gap5Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private theorem check_0000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_split box_0000 false check_00000 check_00001

private def box_0001 : RayRectangle := box_000.half true true

private def box_00010 : RayRectangle := box_0001.half false false

private def box_000100 : RayRectangle := box_00010.half true false

private def box_0001000 : RayRectangle := box_000100.half false false

private def box_00010000 : RayRectangle := box_0001000.half true false

private def box_000100000 : RayRectangle := box_00010000.half false false

private theorem check_000100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100000 :=
  adaptiveCornerCheck_omitted (r:=box_000100000) (main:=1) ![⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2697513854924,2697513854951),
    (6666666666663,6666666666715),
    (5634096291049,5634096291111)⟩,⟨(3009222285514,3009222285541),
    (7142184228789,7142184228836),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000100001 : RayRectangle := box_00010000.half false true

private def box_0001000010 : RayRectangle := box_000100001.half false false

private theorem check_0001000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000010 :=
  adaptiveCornerCheck_omitted (r:=box_0001000010) (main:=1) ![⟨(8790356821163,8790356821174),
    (9629511313651,9629511313660),
    (9440428223900,9440428223913)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2697513854924,2697513854951),
    (6666666666663,6666666666715),
    (5634096291049,5634096291111)⟩,⟨(3499936163738,3499936163766),
    (7371682281898,7371682281942),
    (6165745954114,6165745954171)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001000011 : RayRectangle := box_000100001.half false true

private def box_00010000110 : RayRectangle := box_0001000011.half true false

private theorem check_00010000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000110 :=
  adaptiveCornerCheck_omitted (r:=box_00010000110) (main:=1) ![⟨(8322777298077,8322777298090),
    (9440428223900,9440428223913),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3009222285514,3009222285541),
    (6666666666663,6666666666715),
    (6165745954114,6165745954171)⟩,⟨(4195786660534,4195786660562),
    (7596218781107,7596218781148),
    (6907329645557,6907329645606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010000111 : RayRectangle := box_0001000011.half true true

private theorem check_00010000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000111 :=
  adaptiveCornerCheck_omitted (r:=box_00010000111) (main:=1) ![⟨(8322777298077,8322777298090),
    (9440428223900,9440428223913),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2398568731244,2398568731270),
    (6165745954114,6165745954171),
    (5634096291049,5634096291111)⟩,⟨(3499936163738,3499936163766),
    (7142184228789,7142184228836),
    (6419674209098,6419674209153)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000011 :=
  adaptiveCornerCheck_split box_0001000011 true check_00010000110 check_00010000111

private theorem check_000100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100001 :=
  adaptiveCornerCheck_split box_000100001 false check_0001000010 check_0001000011

private theorem check_00010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000 :=
  adaptiveCornerCheck_split box_00010000 false check_000100000 check_000100001

private def box_00010001 : RayRectangle := box_0001000.half true true

private theorem check_00010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010001 :=
  adaptiveCornerCheck_omitted (r:=box_00010001) (main:=1) ![⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1582545579396,1582545579418),
    (5634096291049,5634096291111),
    (4444444444440,4444444444509)⟩,⟨(2112786109142,2112786109167),
    (6666666666663,6666666666715),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000 :=
  adaptiveCornerCheck_split box_0001000 true check_00010000 check_00010001

private def box_0001001 : RayRectangle := box_000100.half false true

private def box_00010010 : RayRectangle := box_0001001.half true false

private def pw77 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.1)

private def pw78 := cornerPower qLo qHi (3029953/8388608:ℚ) (1990874944160,1990874944184) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (8272833/8388608:ℚ) (9782136812491,9782136812495) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (7455807/8388608:ℚ) (8295784461812,8295784461825) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (4078529/8388608:ℚ) (3188683294231,3188683294259) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw7,pw77,![pw78,pw79,pw80,pw81]⟩

private def pw82 := cornerPower qLo qHi (159147/524288:ℚ) (1511303367252,1511303367275) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (486827/524288:ℚ) (8891432150096,8891432150106) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (430677/524288:ℚ) (7321756732458,7321756732476) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (290219/524288:ℚ) (3916623005654,3916623005682) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw3,pw77,![pw82,pw83,pw84,pw85]⟩

private def pw86 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap8Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-3/8:ℚ) pw86.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw86 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw87 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.1)

private def pw88 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (HlawkaLower.criticalCornerPowers.2.2.1.1)

private def shift_00010010 : Fin 3 → ℚ := ![(113867/1048576:ℚ), (5531767/16777216:ℚ), (-1177659/2097152:ℚ)]

private def mixed_00010010 : ℚ := (10831/131072:ℚ)

private def form_00010010 : CornerBilinear := cornerBilinearOf 1 shift_00010010 mixed_00010010

private theorem check_00010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010010) (cross:=mixed_00010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010010) (ps:=profiles) box_00010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt14 pt11 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw87,pw20,pw43,pw88] (by decide +kernel) (gx:=gap6Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private def box_00010011 : RayRectangle := box_0001001.half true true

private def box_000100110 : RayRectangle := box_00010011.half false false

private def box_0001001100 : RayRectangle := box_000100110.half true false

private theorem check_0001001100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001001100 :=
  adaptiveCornerCheck_omitted (r:=box_0001001100) (main:=1) ![⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1840611287094,1840611287117),
    (5634096291049,5634096291111),
    (5064145854069,5064145854135)⟩,⟨(3333333333331,3333333333358),
    (7142184228789,7142184228836),
    (6165745954114,6165745954171)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001001101 : RayRectangle := box_000100110.half true true

private theorem check_0001001101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001001101 :=
  adaptiveCornerCheck_omitted (r:=box_0001001101) (main:=1) ![⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1339159542896,1339159542917),
    (5064145854069,5064145854135),
    (4444444444440,4444444444509)⟩,⟨(2697513854924,2697513854951),
    (6666666666663,6666666666715),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000100110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100110 :=
  adaptiveCornerCheck_split box_000100110 true check_0001001100 check_0001001101

private def box_000100111 : RayRectangle := box_00010011.half false true

private def pw89 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw90 := cornerPower qLo qHi (11151401/33554432:ℚ) (1744703023915,1744703023938) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (32122921/33554432:ℚ) (9332305640578,9332305640586) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (28694487/33554432:ℚ) (7803681517080,7803681517096) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (17442857/33554432:ℚ) (3545365423294,3545365423321) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw89,pw77,![pw90,pw91,pw92,pw93]⟩

private def pw94 := cornerPower qLo qHi (1954439/8388608:ℚ) (993677127192,993677127211) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (8245895/8388608:ℚ) (9731699746028,9731699746032) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (6958457/8388608:ℚ) (7435969067137,7435969067154) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (3527303/8388608:ℚ) (2533158730057,2533158730083) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw89,pw66,![pw94,pw95,pw96,pw97]⟩

private def pw98 := cornerPower qLo qHi (1718059/8388608:ℚ) (810051590619,810051590635) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (8009515/8388608:ℚ) (9293260657021,9293260657029) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (6670549/8388608:ℚ) (6954266707747,6954266707767) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (3815211/8388608:ℚ) (2868608357422,2868608357449) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw3,pw66,![pw98,pw99,pw100,pw101]⟩

private def gap9Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-3/4:ℚ) pw18.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw102 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap10Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-1/4:ℚ) pw102.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw102 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw103 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw104 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.1)

private def shift_000100111 : Fin 3 → ℚ := ![(72001/524288:ℚ), (1542055/4194304:ℚ), (-121293/262144:ℚ)]

private def mixed_000100111 : ℚ := (20473/131072:ℚ)

private def form_000100111 : CornerBilinear := cornerBilinearOf 1 shift_000100111 mixed_000100111

private theorem check_000100111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100111) (cross:=mixed_000100111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100111) (ps:=profiles) box_000100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt17 pt15 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw20,pw16,pw104] (by decide +kernel) (gx:=gap9Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_00010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010011 :=
  adaptiveCornerCheck_split box_00010011 false check_000100110 check_000100111

private theorem check_0001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001001 :=
  adaptiveCornerCheck_split box_0001001 true check_00010010 check_00010011

private theorem check_000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100 :=
  adaptiveCornerCheck_split box_000100 false check_0001000 check_0001001

private def box_000101 : RayRectangle := box_00010.half true true

private def box_0001010 : RayRectangle := box_000101.half true false

private def box_00010100 : RayRectangle := box_0001010.half false false

private theorem check_00010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010100 :=
  adaptiveCornerCheck_omitted (r:=box_00010100) (main:=1) ![⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩,⟨(1111111111109,1111111111128),
    (5634096291049,5634096291111),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010101 : RayRectangle := box_0001010.half false true

private theorem check_00010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010101 :=
  adaptiveCornerCheck_omitted (r:=box_00010101) (main:=1) ![⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩,⟨(2112786109142,2112786109167),
    (6666666666663,6666666666715),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010 :=
  adaptiveCornerCheck_split box_0001010 false check_00010100 check_00010101

private def box_0001011 : RayRectangle := box_000101.half true true

private def box_00010110 : RayRectangle := box_0001011.half false false

private theorem check_00010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010110 :=
  adaptiveCornerCheck_omitted (r:=box_00010110) (main:=1) ![⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(123456790122,123456790128),
    (2962962962958,2962962963027),
    (0,0)⟩,⟨(370370370368,370370370380),
    (4444444444440,4444444444509),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010111 : RayRectangle := box_0001011.half false true

private theorem check_00010111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010111 :=
  adaptiveCornerCheck_omitted (r:=box_00010111) (main:=1) ![⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(123456790122,123456790128),
    (2962962962958,2962962963027),
    (0,0)⟩,⟨(1111111111109,1111111111128),
    (5634096291049,5634096291111),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011 :=
  adaptiveCornerCheck_split box_0001011 false check_00010110 check_00010111

private theorem check_000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101 :=
  adaptiveCornerCheck_split box_000101 true check_0001010 check_0001011

private theorem check_00010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010 :=
  adaptiveCornerCheck_split box_00010 true check_000100 check_000101

private def box_00011 : RayRectangle := box_0001.half false true

private def box_000110 : RayRectangle := box_00011.half true false

private def pw105 := cornerPower qLo qHi (794239/8388608:ℚ) (238458365775,238458365784) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (7085695/8388608:ℚ) (7652625266035,7652625266052) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (5497217/8388608:ℚ) (5117818232116,5117818232142) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (4988543/8388608:ℚ) (4387815102248,4387815102275) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw47,pw66,![pw105,pw106,pw107,pw108]⟩

private def gap11Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw102.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw102 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw109 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def shift_000110 : Fin 3 → ℚ := ![(698085/4194304:ℚ), (805355/2097152:ℚ), (-481617/1048576:ℚ)]

private def mixed_000110 : ℚ := (199061/1048576:ℚ)

private def form_000110 : CornerBilinear := cornerBilinearOf 1 shift_000110 mixed_000110

private theorem check_000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000110) (cross:=mixed_000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000110) (ps:=profiles) box_000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt18 pt13 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw109,pw19,pw16,pw58] (by decide +kernel) (gx:=gap5Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_000111 : RayRectangle := box_00011.half true true

private def box_0001110 : RayRectangle := box_000111.half true false

private def pw110 := cornerPower qLo qHi (3706449/33554432:ℚ) (304453363456,304453363466) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (33066577/33554432:ℚ) (9770540861740,9770540861745) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (25653679/33554432:ℚ) (6534208666019,6534208666040) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (12095057/33554432:ℚ) (1984433690214,1984433690239) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw3,pw17,![pw110,pw111,pw112,pw113]⟩

private def pw114 := cornerPower qLo qHi (398815/33554432:ℚ) (8891630559,8891630563) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (29758943/33554432:ℚ) (8267460273031,8267460273044) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (20572705/33554432:ℚ) (4605335303789,4605335303816) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (17176031/33554432:ℚ) (3459791997431,3459791997459) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw47,pw17,![pw114,pw115,pw116,pw117]⟩

private def pw118 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap12Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw118.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw118 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw119 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0001110 : Fin 3 → ℚ := ![(318579/1048576:ℚ), (4278957/8388608:ℚ), (94303/2097152:ℚ)]

private def mixed_0001110 : ℚ := (193823/262144:ℚ)

private def form_0001110 : CornerBilinear := cornerBilinearOf 1 shift_0001110 mixed_0001110

private theorem check_0001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001110) (cross:=mixed_0001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001110) (ps:=profiles) box_0001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt20 pt19 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw119,pw20,pw58,pw44] (by decide +kernel) (gx:=gap5Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_0001111 : RayRectangle := box_000111.half true true

private def box_00011110 : RayRectangle := box_0001111.half false false

private theorem check_00011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011110 :=
  adaptiveCornerCheck_omitted (r:=box_00011110) (main:=1) ![⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(123456790122,123456790128),
    (2962962962958,2962962963027),
    (0,0)⟩,⟨(2112786109142,2112786109167),
    (6666666666663,6666666666715),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00011111 : RayRectangle := box_0001111.half false true

private def box_000111110 : RayRectangle := box_00011111.half true false

private def pw120 := cornerPower qLo qHi (1958937/33554432:ℚ) (110811575443,110811575449) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (31319065/33554432:ℚ) (8964879858230,8964879858239) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (23206887/33554432:ℚ) (5574362321423,5574362321448) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (14541849/33554432:ℚ) (2657370769726,2657370769753) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw28,pw17,![pw120,pw121,pw122,pw123]⟩

private def pw124 := cornerPower qLo qHi (625505/33554432:ℚ) (18145839811,18145839815) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (32082785/33554432:ℚ) (9313831330089,9313831330096) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (22443167/33554432:ℚ) (5286415993840,5286415993866) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (13208417/33554432:ℚ) (2281655530327,2281655530353) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw28,pw15,![pw124,pw125,pw126,pw127]⟩

private def pw128 := cornerPower qLo qHi (115003/8388608:ℚ) (11149243544,11149243548) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (7749317/8388608:ℚ) (8819324666650,8819324666661) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (4833595/8388608:ℚ) (4173773200415,4173773200443) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (4079301/8388608:ℚ) (3189639977471,3189639977499) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw47,pw15,![pw128,pw129,pw130,pw131]⟩

private def gap13Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-1/2:ℚ) pw57.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw57 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw132 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.1)

private def gap14Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw132.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw132 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw133 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_000111110 : Fin 3 → ℚ := ![(46445/65536:ℚ), (13014729/16777216:ℚ), (2088169/1048576:ℚ)]

private def mixed_000111110 : ℚ := (474605/131072:ℚ)

private def form_000111110 : CornerBilinear := cornerBilinearOf 1 shift_000111110 mixed_000111110

private theorem check_000111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000111110) (cross:=mixed_000111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000111110) (ps:=profiles) box_000111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt23 pt21 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw132,pw19,pw45,pw133] (by decide +kernel) (gx:=gap13Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_000111111 : RayRectangle := box_00011111.half true true

private def box_0001111110 : RayRectangle := box_000111111.half false false

private theorem check_0001111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001111110 :=
  adaptiveCornerCheck_omitted (r:=box_0001111110) (main:=1) ![⟨(4376936354876,4376936354903),
    (7596218781107,7596218781148),
    (7142184228789,7142184228836)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(41152263373,41152263377),
    (1975308641971,1975308642033),
    (0,0)⟩,⟨(2697513854924,2697513854951),
    (6666666666663,6666666666715),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001111111 : RayRectangle := box_000111111.half false true

private theorem check_0001111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001111111 :=
  adaptiveCornerCheck_omitted (r:=box_0001111111) (main:=1) ![⟨(3669518874201,3669518874229),
    (7142184228789,7142184228836),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(41152263373,41152263377),
    (1975308641971,1975308642033),
    (0,0)⟩,⟨(3333333333331,3333333333358),
    (7142184228789,7142184228836),
    (6165745954114,6165745954171)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111111 :=
  adaptiveCornerCheck_split box_000111111 false check_0001111110 check_0001111111

private theorem check_00011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011111 :=
  adaptiveCornerCheck_split box_00011111 true check_000111110 check_000111111

private theorem check_0001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001111 :=
  adaptiveCornerCheck_split box_0001111 false check_00011110 check_00011111

private theorem check_000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111 :=
  adaptiveCornerCheck_split box_000111 true check_0001110 check_0001111

private theorem check_00011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011 :=
  adaptiveCornerCheck_split box_00011 true check_000110 check_000111

private theorem check_0001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001 :=
  adaptiveCornerCheck_split box_0001 false check_00010 check_00011

private theorem check_000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_split box_000 true check_0000 check_0001

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half true false

private def box_00100 : RayRectangle := box_0010.half false false

private def box_001000 : RayRectangle := box_00100.half true false

private def box_0010000 : RayRectangle := box_001000.half true false

private def box_00100000 : RayRectangle := box_0010000.half false false

private theorem check_00100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000 :=
  adaptiveCornerCheck_omitted (r:=box_00100000) (main:=1) ![⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(123456790122,123456790128),
    (0,0),
    (2962962962958,2962962963027)⟩,⟨(0,0),
    (2962962962958,2962962963027),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00100001 : RayRectangle := box_0010000.half false true

private theorem check_00100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100001 :=
  adaptiveCornerCheck_omitted (r:=box_00100001) (main:=1) ![⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(123456790122,123456790128),
    (0,0),
    (2962962962958,2962962963027)⟩,⟨(370370370368,370370370380),
    (4444444444440,4444444444509),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000 :=
  adaptiveCornerCheck_split box_0010000 false check_00100000 check_00100001

private def box_0010001 : RayRectangle := box_001000.half true true

private def pw134 := cornerPower qLo qHi (386107/33554432:ℚ) (8446772548,8446772552) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (38134843/33554432:ℚ) (12248408123688,12248408123708) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (28974021/33554432:ℚ) (7924515393922,7924515393938) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw0,pw17,![pw134,pw135,pw136,pw134]⟩

private def pw137 := cornerPower qLo qHi (827929/16777216:ℚ) (84895959625,84895959631) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (20143591/16777216:ℚ) (13362046082048,13362046082077) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (13410841/16777216:ℚ) (7011975559648,7011975559668) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw0,pw66,![pw137,pw138,pw139,pw137]⟩

private def pw140 := cornerPower qLo qHi (2154545/33554432:ℚ) (128854536463,128854536470) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (35594191/33554432:ℚ) (10980481291358,10980481291368) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (23126065/33554432:ℚ) (5543623722240,5543623722265) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (6234063/33554432:ℚ) (694106584285,694106584301) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw3,pw17,![pw140,pw141,pw142,pw143]⟩

private def pw144 := cornerPower qLo qHi (5228609/33554432:ℚ) (525241182814,525241182828) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (36714431/33554432:ℚ) (11533238873023,11533238873037) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (22005825/33554432:ℚ) (5124074969557,5124074969583) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (3159999/33554432:ℚ) (236444222514,236444222523) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw3,pw66,![pw144,pw145,pw146,pw147]⟩

private def gap15Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw118.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw118 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw148 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (HlawkaLower.criticalCornerPowers.2.2.1.2.1)

private def pw149 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (HlawkaLower.criticalCornerPowers.2.1.1)

private def shift_0010001 : Fin 3 → ℚ := ![(2685751/4194304:ℚ), (3292769/4194304:ℚ), (-4073209/2097152:ℚ)]

private def mixed_0010001 : ℚ := (-1032099/524288:ℚ)

private def form_0010001 : CornerBilinear := cornerBilinearOf 1 shift_0010001 mixed_0010001

private theorem check_0010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010001) (cross:=mixed_0010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010001) (ps:=profiles) box_0010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt26 pt27 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw148,pw76,pw16,pw149] (by decide +kernel) (gx:=gap1Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000 :=
  adaptiveCornerCheck_split box_001000 true check_0010000 check_0010001

private def box_001001 : RayRectangle := box_00100.half true true

private def pw150 := cornerPower qLo qHi (3916241/16777216:ℚ) (996645415692,996645415710) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (21249583/16777216:ℚ) (14543385606520,14543385606560) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (12304849/16777216:ℚ) (6117795157656,6117795157679) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw0,pw47,![pw150,pw151,pw152,pw150]⟩

private def pw153 := cornerPower qLo qHi (744953/2097152:ℚ) (1938910286412,1938910286437) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (2400775/2097152:ℚ) (12390004280258,12390004280279) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (1269241/2097152:ℚ) (4511720206397,4511720206424) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (220665/2097152:ℚ) (281884236626,281884236636) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw3,pw47,![pw153,pw154,pw155,pw156]⟩

private def gap16Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw102.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw102 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw157 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.1)

private def shift_001001 : Fin 3 → ℚ := ![(70973/262144:ℚ), (4531519/8388608:ℚ), (-1009595/1048576:ℚ)]

private def mixed_001001 : ℚ := (-514015/1048576:ℚ)

private def form_001001 : CornerBilinear := cornerBilinearOf 1 shift_001001 mixed_001001

private theorem check_001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001001) (cross:=mixed_001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001001) (ps:=profiles) box_001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt29 pt28 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw86,pw157,pw58,pw102] (by decide +kernel) (gx:=gap1Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_00100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100 :=
  adaptiveCornerCheck_split box_00100 true check_001000 check_001001

private def box_00101 : RayRectangle := box_0010.half false true

private def box_001010 : RayRectangle := box_00101.half true false

private def box_0010100 : RayRectangle := box_001010.half true false

private theorem check_0010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010100 :=
  adaptiveCornerCheck_omitted (r:=box_0010100) (main:=1) ![⟨(4747636738191,4747636738218),
    (8451144436577,8451144436606),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(123456790122,123456790128),
    (0,0),
    (2962962962958,2962962963027)⟩,⟨(1582545579396,1582545579418),
    (6666666666663,6666666666715),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010101 : RayRectangle := box_001010.half true true

private theorem check_0010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010101 :=
  adaptiveCornerCheck_omitted (r:=box_0010101) (main:=1) ![⟨(4747636738191,4747636738218),
    (8451144436577,8451144436606),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(704262036380,704262036395),
    (5634096291049,5634096291111),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001010 :=
  adaptiveCornerCheck_split box_001010 true check_0010100 check_0010101

private def box_001011 : RayRectangle := box_00101.half true true

private theorem check_001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001011 :=
  adaptiveCornerCheck_omitted (r:=box_001011) (main:=1) ![⟨(4747636738191,4747636738218),
    (8451144436577,8451144436606),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(0,0),
    (4444444444440,4444444444509),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00101 :=
  adaptiveCornerCheck_split box_00101 true check_001010 check_001011

private theorem check_0010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_split box_0010 false check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private def pw158 := cornerPower qLo qHi (5412309/8388608:ℚ) (4993097414628,4993097414655) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (11364907/8388608:ℚ) (16181489376758,16181489376813) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw158,pw159,pw158,pw158]⟩

private def pw160 := cornerPower qLo qHi (26237935/33554432:ℚ) (6771640997350,6771640997371) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (40870929/33554432:ℚ) (13670210649086,13670210649118) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (17849327/33554432:ℚ) (3677200641163,3677200641191) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw160,pw161,pw162,pw162]⟩

private def gap17Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw57.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw57 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw163 := cornerPower (2-qHi) (2-qLo) (8/11:ℚ) (8761918193088,8761918193121) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def shift_00110 : Fin 3 → ℚ := ![(609471/4194304:ℚ), (2105539/4194304:ℚ), (-3717939/4194304:ℚ)]

private def mixed_00110 : ℚ := (-501933/2097152:ℚ)

private def form_00110 : CornerBilinear := cornerBilinearOf 1 shift_00110 mixed_00110

private theorem check_00110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110) (cross:=mixed_00110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110) (ps:=profiles) box_00110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt31 pt30 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw58,pw163,pw18,pw88] (by decide +kernel) (gx:=gap1Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_00111 : RayRectangle := box_0011.half false true

private theorem check_00111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00111 :=
  adaptiveCornerCheck_omitted (r:=box_00111) (main:=1) ![⟨(4747636738191,4747636738218),
    (8451144436577,8451144436606),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (0,0),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0011 :=
  adaptiveCornerCheck_split box_0011 false check_00110 check_00111

private theorem check_001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001 :=
  adaptiveCornerCheck_split box_001 true check_0010 check_0011

private theorem check_00 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_split box_00 true check_000 check_001

private def box_01 : RayRectangle := box_0.half false true

private def box_010 : RayRectangle := box_01.half true false

private def box_0100 : RayRectangle := box_010.half false false

private def box_01000 : RayRectangle := box_0100.half true false

private def pw164 := cornerPower qLo qHi (19244095/33554432:ℚ) (4142924331440,4142924331468) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (22698945/33554432:ℚ) (5382224119167,5382224119193) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (44409919/33554432:ℚ) (15593285373168,15593285373217) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw66,pw0,![pw164,pw164,pw165,pw166]⟩

private def pw167 := cornerPower qLo qHi (5436497/33554432:ℚ) (558723475821,558723475835) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (22213713/33554432:ℚ) (5201009799763,5201009799789) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (19729327/33554432:ℚ) (4309709727985,4309709728013) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (30602321/33554432:ℚ) (8641887179135,8641887179147) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw66,pw47,![pw167,pw168,pw169,pw170]⟩

private def pw171 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def shift_01000 : Fin 3 → ℚ := ![(-185773/2097152:ℚ), (3840265/16777216:ℚ), (-5725487/8388608:ℚ)]

private def mixed_01000 : ℚ := (-306497/2097152:ℚ)

private def form_01000 : CornerBilinear := cornerBilinearOf 1 shift_01000 mixed_01000

private theorem check_01000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01000) (cross:=mixed_01000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01000) (ps:=profiles) box_01000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt13 pt33 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw58,pw58,pw171] (by decide +kernel) (gx:=gap11Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_01001 : RayRectangle := box_0100.half true true

private def pw172 := cornerPower qLo qHi (0:ℚ) (0,0) (HlawkaLower.criticalCornerPowers.1.2.2.1)

private def pw173 := cornerPower qLo qHi (445815/8388608:ℚ) (95479352444,95479352450) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (7942793/8388608:ℚ) (9170858439884,9170858439892) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (4640119/8388608:ℚ) (3912098709815,3912098709842) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (3748489/8388608:ℚ) (2789502584677,2789502584704) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw47,pw172,![pw173,pw174,pw175,pw176]⟩

private def pw177 := cornerPower qLo qHi (2844221/16777216:ℚ) (600315780135,600315780149) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (13932995/16777216:ℚ) (7449592087359,7449592087377) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (7038525/16777216:ℚ) (2524012714272,2524012714298) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (9738691/16777216:ℚ) (4222807189051,4222807189079) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw66,pw172,![pw177,pw178,pw179,pw180]⟩

private def gap18Cap : ℚ := 4*(pw66.cert.values.hi)

private theorem gap18 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_uniform pw66 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw181 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (HlawkaLower.criticalCornerPowers.2.1.2.2.1)

private def shift_01001 : Fin 3 → ℚ := ![(144561/2097152:ℚ), (897949/2097152:ℚ), (-148885/524288:ℚ)]

private def mixed_01001 : ℚ := (354171/2097152:ℚ)

private def form_01001 : CornerBilinear := cornerBilinearOf 1 shift_01001 mixed_01001

private theorem check_01001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01001) (cross:=mixed_01001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01001) (ps:=profiles) box_01001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt35 pt34 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw181,pw19,pw45,pw43] (by decide +kernel) (gx:=gap11Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private theorem check_0100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0100 :=
  adaptiveCornerCheck_split box_0100 true check_01000 check_01001

private def box_0101 : RayRectangle := box_010.half false true

private def pw182 := cornerPower qLo qHi (7651763/16777216:ℚ) (2881334929422,2881334929449) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (9125453/16777216:ℚ) (3809185810975,3809185811002) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (24428979/16777216:ℚ) (18140229271865,18140229271941) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw172,pw0,![pw182,pw182,pw183,pw184]⟩

private def pw185 := cornerPower qLo qHi (5037219/16777216:ℚ) (1485289221360,1485289221382) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (11739997/16777216:ℚ) (5678694913974,5678694913999) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw172,pw172,![pw185,pw186,pw185,pw186]⟩

private def gap19Cap : ℚ := 4*(pw17.cert.values.hi)

private theorem gap19 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_uniform pw17 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap20Cap : ℚ := 4*(pw47.cert.values.hi)

private theorem gap20 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_uniform pw47 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw187 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw188 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.1)

private def pw189 := cornerPower (2-qHi) (2-qLo) (32/47:ℚ) (8525313722457,8525313722495) (by decide +kernel)

private def shift_0101 : Fin 3 → ℚ := ![(-47923/1048576:ℚ), (3351389/8388608:ℚ), (-2150187/4194304:ℚ)]

private def mixed_0101 : ℚ := (-445427/4194304:ℚ)

private def form_0101 : CornerBilinear := cornerBilinearOf 1 shift_0101 mixed_0101

private theorem check_0101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101) (cross:=mixed_0101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101) (ps:=profiles) box_0101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt36 pt37 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw187,pw75,pw188,pw189] (by decide +kernel) (gx:=gap19Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_split box_010 false check_0100 check_0101

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def box_011000 : RayRectangle := box_01100.half true false

private def box_0110000 : RayRectangle := box_011000.half false false

private def box_01100000 : RayRectangle := box_0110000.half true false

private def box_011000000 : RayRectangle := box_01100000.half true false

private def pw190 := cornerPower qLo qHi (3278839/33554432:ℚ) (250692097049,250692097059) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (32372745/33554432:ℚ) (9447601249626,9447601249633) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (17958903/33554432:ℚ) (3713043970575,3713043970603) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (13498377/33554432:ℚ) (2361552005292,2361552005318) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw47,pw15,![pw190,pw191,pw192,pw193]⟩

private def pw194 := cornerPower qLo qHi (1828341/16777216:ℚ) (297999629000,297999629010) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (14948875/16777216:ℚ) (8328663831464,8328663831477) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (8119797/16777216:ℚ) (3165628017257,3165628017285) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (8657419/16777216:ℚ) (3504212320139,3504212320167) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw77,pw172,![pw194,pw195,pw196,pw197]⟩

private def pw198 := cornerPower qLo qHi (2633353/16777216:ℚ) (531319816648,531319816662) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (15192439/16777216:ℚ) (8544765929034,8544765929046) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (7876233/16777216:ℚ) (3016450408936,3016450408964) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (7852407/16777216:ℚ) (3002000564174,3002000564201) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw77,pw15,![pw198,pw199,pw200,pw201]⟩

private def gap21Cap : ℚ := 4*(pw56.cert.values.hi)

private theorem gap21 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_uniform pw56 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_011000000 : Fin 3 → ℚ := ![(111865/1048576:ℚ), (1875067/4194304:ℚ), (-904783/1048576:ℚ)]

private def mixed_011000000 : ℚ := (-114445/131072:ℚ)

private def form_011000000 : CornerBilinear := cornerBilinearOf 1 shift_011000000 mixed_011000000

private theorem check_011000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011000000) (cross:=mixed_011000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011000000) (ps:=profiles) box_011000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt39 pt40 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw149,pw19,pw104,pw133] (by decide +kernel) (gx:=gap8Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_011000001 : RayRectangle := box_01100000.half true true

private theorem check_011000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000001 :=
  adaptiveCornerCheck_omitted (r:=box_011000001) (main:=1) ![⟨(2697513854924,2697513854951),
    (6666666666663,6666666666715),
    (5634096291049,5634096291111)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(3009222285514,3009222285541),
    (7142184228789,7142184228836),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100000 :=
  adaptiveCornerCheck_split box_01100000 true check_011000000 check_011000001

private def box_01100001 : RayRectangle := box_0110000.half true true

private theorem check_01100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100001 :=
  adaptiveCornerCheck_omitted (r:=box_01100001) (main:=1) ![⟨(2697513854924,2697513854951),
    (6666666666663,6666666666715),
    (5634096291049,5634096291111)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(2112786109142,2112786109167),
    (6666666666663,6666666666715),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0110000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110000 :=
  adaptiveCornerCheck_split box_0110000 true check_01100000 check_01100001

private def box_0110001 : RayRectangle := box_011000.half false true

private def pw202 := cornerPower qLo qHi (646461/2097152:ℚ) (1548621742038,1548621742061) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (1974979/2097152:ℚ) (9092516670979,9092516670988) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (908605/2097152:ℚ) (2656163381351,2656163381377) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (664259/2097152:ℚ) (1616739955651,1616739955674) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw77,pw66,![pw202,pw203,pw204,pw205]⟩

private def pw206 := cornerPower qLo qHi (12593047/33554432:ℚ) (2115483969125,2115483969150) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (29349993/33554432:ℚ) (8088114397962,8088114397977) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (12572777/33554432:ℚ) (2110089519991,2110089520016) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw66,pw66,![pw206,pw207,pw206,pw208]⟩

private def gap22Cap : ℚ := 4*(pw17.cert.values.hi)

private theorem gap22 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_uniform pw17 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0110001 : Fin 3 → ℚ := ![(4087/131072:ℚ), (3512627/8388608:ℚ), (-3146123/4194304:ℚ)]

private def mixed_0110001 : ℚ := (-217911/524288:ℚ)

private def form_0110001 : CornerBilinear := cornerBilinearOf 1 shift_0110001 mixed_0110001

private theorem check_0110001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110001) (cross:=mixed_0110001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110001) (ps:=profiles) box_0110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt42 pt36 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw109,pw19,pw57,pw187] (by decide +kernel) (gx:=gap10Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private theorem check_011000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000 :=
  adaptiveCornerCheck_split box_011000 false check_0110000 check_0110001

private def box_011001 : RayRectangle := box_01100.half true true

private theorem check_011001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011001 :=
  adaptiveCornerCheck_omitted (r:=box_011001) (main:=1) ![⟨(2112786109142,2112786109167),
    (6666666666663,6666666666715),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(1111111111109,1111111111128),
    (6666666666663,6666666666715),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_split box_01100 true check_011000 check_011001

private def box_01101 : RayRectangle := box_0110.half true true

private theorem check_01101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01101 :=
  adaptiveCornerCheck_omitted (r:=box_01101) (main:=1) ![⟨(2112786109142,2112786109167),
    (6666666666663,6666666666715),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(370370370368,370370370380),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_split box_0110 true check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half false true

private def box_01110 : RayRectangle := box_0111.half true false

private def box_011100 : RayRectangle := box_01110.half false false

private def box_0111000 : RayRectangle := box_011100.half true false

private def pw209 := cornerPower qLo qHi (3916923/16777216:ℚ) (996920519593,996920519611) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (12860293/16777216:ℚ) (6561239841578,6561239841600) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (6014075/16777216:ℚ) (1967063064964,1967063064988) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (10763141/16777216:ℚ) (4948226332969,4948226332995) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw17,pw172,![pw209,pw210,pw211,pw212]⟩

private def pw213 := cornerPower qLo qHi (14912949/33554432:ℚ) (2765653882012,2765653882039) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (27030091/33554432:ℚ) (7098527071896,7098527071915) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (10718645/33554432:ℚ) (1638614253836,1638614253859) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (14447179/33554432:ℚ) (2630003251674,2630003251700) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw17,pw66,![pw213,pw214,pw215,pw216]⟩

private def pw217 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.1)

private def shift_0111000 : Fin 3 → ℚ := ![(-12063/524288:ℚ), (3398983/8388608:ℚ), (-3059297/4194304:ℚ)]

private def mixed_0111000 : ℚ := (-87249/262144:ℚ)

private def form_0111000 : CornerBilinear := cornerBilinearOf 1 shift_0111000 mixed_0111000

private theorem check_0111000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111000) (cross:=mixed_0111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111000) (ps:=profiles) box_0111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt43 pt44 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw87,pw16,pw217,pw88] (by decide +kernel) (gx:=gap12Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private def box_0111001 : RayRectangle := box_011100.half true true

private theorem check_0111001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0111001 :=
  adaptiveCornerCheck_omitted (r:=box_0111001) (main:=1) ![⟨(704262036380,704262036395),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(2697513854924,2697513854951),
    (7596218781107,7596218781148),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_011100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011100 :=
  adaptiveCornerCheck_split box_011100 true check_0111000 check_0111001

private def box_011101 : RayRectangle := box_01110.half false true

private def pw218 := cornerPower qLo qHi (22229413/33554432:ℚ) (5206837200943,5206837200969) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (28102235/33554432:ℚ) (7549941291397,7549941291414) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (9646501/33554432:ℚ) (1386541516058,1386541516080) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (7130715/33554432:ℚ) (858870279457,858870279475) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw17,pw47,![pw218,pw219,pw220,pw221]⟩

private def pw222 := cornerPower qLo qHi (12361947/16777216:ℚ) (6162850591565,6162850591588) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (12803877/16777216:ℚ) (6515678300408,6515678300430) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (3973339/16777216:ℚ) (1019774342552,1019774342571) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (4415269/16777216:ℚ) (1205307383665,1205307383685) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw172,pw47,![pw222,pw223,pw224,pw225]⟩

private def gap23Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap23 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap24Cap : ℚ := 4*(pw66.cert.values.hi)

private theorem gap24 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_uniform pw66 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_011101 : Fin 3 → ℚ := ![(-8965/131072:ℚ), (3351389/8388608:ℚ), (-391303/524288:ℚ)]

private def mixed_011101 : ℚ := (-253889/1048576:ℚ)

private def form_011101 : CornerBilinear := cornerBilinearOf 1 shift_011101 mixed_011101

private theorem check_011101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011101) (cross:=mixed_011101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011101) (ps:=profiles) box_011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt46 pt38 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw75,pw86,pw45] (by decide +kernel) (gx:=gap23Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private theorem check_01110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01110 :=
  adaptiveCornerCheck_split box_01110 false check_011100 check_011101

private def box_01111 : RayRectangle := box_0111.half true true

private theorem check_01111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01111 :=
  adaptiveCornerCheck_omitted (r:=box_01111) (main:=1) ![⟨(370370370368,370370370380),
    (4444444444440,4444444444509),
    (0,0)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(370370370368,370370370380),
    (6666666666663,6666666666715),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_split box_0111 true check_01110 check_01111

private theorem check_011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 false check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 true check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def box_10 : RayRectangle := box_1.half false false

private def box_100 : RayRectangle := box_10.half true false

private def pw226 := cornerPower qLo qHi (7475181/33554432:ℚ) (925552996285,925552996303) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (9302035/33554432:ℚ) (1308890744289,1308890744310) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (57806829/33554432:ℚ) (23681789200418,23681789200558) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw47,pw0,![pw226,pw226,pw227,pw228]⟩

private def pw229 := cornerPower qLo qHi (5056779/8388608:ℚ) (4483322698437,4483322698465) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (3331829/8388608:ℚ) (2314294542950,2314294542976) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (862475/8388608:ℚ) (271735752089,271735752099) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (7526133/8388608:ℚ) (8420147875807,8420147875820) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw47,pw172,![pw229,pw230,pw231,pw232]⟩

private def pw233 := cornerPower (2-qHi) (2-qLo) (4/7:ℚ) (7927387655248,7927387655298) (by decide +kernel)

private def shift_100 : Fin 3 → ℚ := ![(-882035/4194304:ℚ), (3351389/8388608:ℚ), (-2150187/4194304:ℚ)]

private def mixed_100 : ℚ := (-2324333/8388608:ℚ)

private def form_100 : CornerBilinear := cornerBilinearOf 1 shift_100 mixed_100

private theorem check_100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100) (cross:=mixed_100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100) (ps:=profiles) box_100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt38 pt48 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw44,pw45,pw104,pw233] (by decide +kernel) (gx:=gap24Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_101 : RayRectangle := box_10.half true true

private def pw234 := cornerPower qLo qHi (19953603/16777216:ℚ) (13162850379975,13162850380002) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (13600829/16777216:ℚ) (7170071905728,7170071905747) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (3176387/16777216:ℚ) (715172034177,715172034193) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw172,pw0,![pw234,pw235,pw236,pw236]⟩

private def pw237 := cornerPower qLo qHi (51443683/33554432:ℚ) (19685242413543,19685242413636) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (15665181/33554432:ℚ) (2990001893796,2990001893823) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (1112035/33554432:ℚ) (45168915181,45168915185) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw47,pw0,![pw237,pw238,pw239,pw239]⟩

private def gap25Cap : ℚ := 4*(pw47.cert.values.hi)

private theorem gap25 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_uniform pw47 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw240 := cornerPower (2-qHi) (2-qLo) (16/25:ℚ) (8309165726911,8309165726954) (by decide +kernel)

private def shift_101 : Fin 3 → ℚ := ![(-882035/4194304:ℚ), (3351389/8388608:ℚ), (-203993/262144:ℚ)]

private def mixed_101 : ℚ := (-1383799/8388608:ℚ)

private def form_101 : CornerBilinear := cornerBilinearOf 1 shift_101 mixed_101

private theorem check_101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101) (cross:=mixed_101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101) (ps:=profiles) box_101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt50 pt49 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw240,pw58,pw181,pw67] (by decide +kernel) (gx:=gap24Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private theorem check_10 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10 :=
  adaptiveCornerCheck_split box_10 true check_100 check_101

private def box_11 : RayRectangle := box_1.half false true

private def pw241 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw242 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pt52 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw241,pw241,pw241,pw242]⟩

private def pw243 := cornerPower qLo qHi (64319673/33554432:ℚ) (28047928510561,28047928510759) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (2789191/33554432:ℚ) (194003678955,194003678963) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw243,pw244,pw244,pw244]⟩

private def gap26Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap26 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw245 := cornerPower (2-qHi) (2-qLo) (16/31:ℚ) (7599480737076,7599480737133) (by decide +kernel)

private def pw246 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw247 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_11 : Fin 3 → ℚ := ![(-449995/2097152:ℚ), (4981553/16777216:ℚ), (-4997407/8388608:ℚ)]

private def mixed_11 : ℚ := (-1343701/4194304:ℚ)

private def form_11 : CornerBilinear := cornerBilinearOf 1 shift_11 mixed_11

private theorem check_11 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11) (cross:=mixed_11)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11) (ps:=profiles) box_11 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt51 pt52 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw245,pw87,pw246,pw247] (by decide +kernel) (gx:=gap17Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private theorem check_1 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_split box_1 false check_10 check_11

private theorem check_root : AdaptiveCornerCheck 1 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 10 → Fin 4 → ℚ := ![![(2179/15840:ℚ), (2059/5280:ℚ), (1871/3960:ℚ), (0:ℚ)], ![(2179/16000:ℚ), (6177/16000:ℚ), (1871/4000:ℚ), (1/100:ℚ)], ![(133/990:ℚ), (173/440:ℚ), (1871/3960:ℚ), (0:ℚ)], ![(133/1000:ℚ), (1557/4000:ℚ), (1871/4000:ℚ), (1/100:ℚ)], ![(247/1980:ℚ), (173/440:ℚ), (1909/3960:ℚ), (0:ℚ)], ![(247/2000:ℚ), (1557/4000:ℚ), (1909/4000:ℚ), (1/100:ℚ)], ![(2179/15840:ℚ), (5999/15840:ℚ), (1277/2640:ℚ), (0:ℚ)], ![(2179/16000:ℚ), (5999/16000:ℚ), (3831/8000:ℚ), (1/100:ℚ)], ![(247/1980:ℚ), (3101/7920:ℚ), (1277/2640:ℚ), (0:ℚ)], ![(247/2000:ℚ), (3101/8000:ℚ), (3831/8000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 10 → Fin 3 → ℚ := ![![(1871/3960:ℚ), (2059/5280:ℚ), (2179/15840:ℚ)], ![(1937395441/4194304000:ℚ), (3295396141/8388608000:ℚ), (1218420977/8388608000:ℚ)], ![(1871/3960:ℚ), (173/440:ℚ), (133/990:ℚ)], ![(3876110747/8388608000:ℚ), (3320356039/8388608000:ℚ), (596070607/4194304000:ℚ)], ![(1909/3960:ℚ), (173/440:ℚ), (247/1980:ℚ)], ![(1980851259/4194304000:ℚ), (414196993/1048576000:ℚ), (556664769/4194304000:ℚ)], ![(1277/2640:ℚ), (5999/15840:ℚ), (2179/15840:ℚ)], ![(992209529/2097152000:ℚ), (1600554811/4194304000:ℚ), (609330131/4194304000:ℚ)], ![(1277/2640:ℚ), (3101/7920:ℚ), (247/1980:ℚ)], ![(994005829/2097152000:ℚ), (3299242381/8388608000:ℚ), (1113342303/8388608000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 10, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 1 x y) h := by
  have hX : box_root.horizontal.Contains x := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hx
  have hY : box_root.vertical.Contains y := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hy
  obtain ⟨h,H⟩ := check_root x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaExplicitHighZeroBox11001100Ray1
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaExplicitHighZeroBox1010000Ray1

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(367/3960:ℚ), (1181/2640:ℚ), (3643/7920:ℚ), (0:ℚ)],![(3643/7920:ℚ), (1181/2640:ℚ), (367/3960:ℚ)]⟩,
  ⟨![(367/4000:ℚ), (3543/8000:ℚ), (3643/8000:ℚ), (1/100:ℚ)],![(1905764399/4194304000:ℚ), (3727673593/8388608000:ℚ), (849405609/8388608000:ℚ)]⟩,
  ⟨![(367/3960:ℚ), (2779/6336:ℚ), (14849/31680:ℚ), (0:ℚ)],![(14849/31680:ℚ), (2779/6336:ℚ), (367/3960:ℚ)]⟩,
  ⟨![(367/4000:ℚ), (2779/6400:ℚ), (14849/32000:ℚ), (1/100:ℚ)],![(3878520561/8388608000:ℚ), (732122677/1677721600:ℚ), (424737027/4194304000:ℚ)]⟩,
  ⟨![(2659/31680:ℚ), (1181/2640:ℚ), (14849/31680:ℚ), (0:ℚ)],![(14849/31680:ℚ), (1181/2640:ℚ), (2659/31680:ℚ)]⟩,
  ⟨![(2659/32000:ℚ), (3543/8000:ℚ), (14849/32000:ℚ), (1/100:ℚ)],![(1939542223/4194304000:ℚ), (933166517/2097152000:ℚ), (388428743/4194304000:ℚ)]⟩
]

private def profiles : List CornerProfile := rayProfiles.map (fun p => cornerProfileOf 1 p.weights p.coefficients)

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

private def pw1 := cornerPower qLo qHi (29974687/33554432:ℚ) (8362659039273,8362659039286) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (37134177/33554432:ℚ) (11742923967296,11742923967312) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw2,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (HlawkaLower.criticalCornerPowers.1.1)

private def pw4 := cornerPower qLo qHi (1877455/4194304:ℚ) (2797079800679,2797079800706) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (3974607/4194304:ℚ) (9182611773653,9182611773661) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (4414001/4194304:ℚ) (10842829205241,10842829205250) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (21926029/33554432:ℚ) (5094656718128,5094656718154) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (28405619/33554432:ℚ) (7679534275065,7679534275081) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (38703245/33554432:ℚ) (12539022823746,12539022823768) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw7,pw8,pw9]⟩

private def pw10 := cornerPower qLo qHi (3615799/16777216:ℚ) (878208716090,878208716107) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (12004407/16777216:ℚ) (5882737153988,5882737154012) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (13161417/16777216:ℚ) (6806402334581,6806402334602) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw12,pw11]⟩

private def pw13 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (HlawkaLower.criticalCornerPowers.1.2.2.2.1)

private def pw14 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.1)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw16 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.1)

private def pw17 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.1)

private def pw18 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0000 : Fin 3 → ℚ := ![(430591/4194304:ℚ), (1786957/16777216:ℚ), (-6045207/8388608:ℚ)]

private def mixed_0000 : ℚ := (32577/524288:ℚ)

private def form_0000 : CornerBilinear := cornerBilinearOf 1 shift_0000 mixed_0000

private theorem check_0000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000) (cross:=mixed_0000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000) (ps:=profiles) box_0000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw16,pw17,pw18] (by decide +kernel) (gx:=gap0Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_0001 : RayRectangle := box_000.half true true

private def box_00010 : RayRectangle := box_0001.half false false

private def box_000100 : RayRectangle := box_00010.half true false

private def pw19 := cornerPower qLo qHi (7797315/33554432:ℚ) (989562296805,989562296823) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (32963139/33554432:ℚ) (9722142488139,9722142488144) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (34145725/33554432:ℚ) (10280736628836,10280736628841) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw19,pw20,pw21,pw19]⟩

private def pw22 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw23 := cornerPower qLo qHi (10934337/33554432:ℚ) (1691183463128,1691183463152) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (27711553/33554432:ℚ) (7384260490546,7384260490564) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (31008703/33554432:ℚ) (8824481866095,8824481866105) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (19322945/33554432:ℚ) (4169861382617,4169861382645) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw22,pw3,![pw23,pw24,pw25,pw26]⟩

private def pw27 := cornerPower qLo qHi (4043019/33554432:ℚ) (349421440866,349421440877) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (29208843/33554432:ℚ) (8026550311351,8026550311365) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (29511413/33554432:ℚ) (8158732026937,8158732026951) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (12431627/33554432:ℚ) (2072666492087,2072666492112) (by decide +kernel)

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

private def pw34 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.1)

private def pw35 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.1)

private def pw36 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.1)

private def pw37 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_000100 : Fin 3 → ℚ := ![(771015/4194304:ℚ), (1829525/8388608:ℚ), (-1703993/4194304:ℚ)]

private def mixed_000100 : ℚ := (331007/1048576:ℚ)

private def form_000100 : CornerBilinear := cornerBilinearOf 1 shift_000100 mixed_000100

private theorem check_000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100) (cross:=mixed_000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100) (ps:=profiles) box_000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw35,pw36,pw37] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_000101 : RayRectangle := box_00010.half true true

private def box_0001010 : RayRectangle := box_000101.half true false

private def box_00010100 : RayRectangle := box_0001010.half false false

private def box_000101000 : RayRectangle := box_00010100.half false false

private def box_0001010000 : RayRectangle := box_000101000.half true false

private theorem check_0001010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010000 :=
  adaptiveCornerCheck_omitted (r:=box_0001010000) (main:=1) ![⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(899171284973,899171284991),
    (4444444444440,4444444444509),
    (3756064194031,3756064194101)⟩,⟨(1111111111109,1111111111128),
    (5064145854069,5064145854135),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001010001 : RayRectangle := box_000101000.half true true

private theorem check_0001010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010001 :=
  adaptiveCornerCheck_omitted (r:=box_0001010001) (main:=1) ![⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(527515193131,527515193144),
    (3756064194031,3756064194101),
    (2962962962958,2962962963027)⟩,⟨(704262036380,704262036395),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000101000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101000 :=
  adaptiveCornerCheck_split box_000101000 true check_0001010000 check_0001010001

private def box_000101001 : RayRectangle := box_00010100.half false true

private def pw38 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw39 := cornerPower qLo qHi (6893199/33554432:ℚ) (813971483268,813971483284) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (32059023/33554432:ℚ) (9302900221918,9302900221926) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (32952689/33554432:ℚ) (9717257894614,9717257894619) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (8990351/33554432:ℚ) (1240063306901,1240063306921) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw38,pw13,![pw39,pw40,pw41,pw42]⟩

private def pw43 := cornerPower qLo qHi (864829/8388608:ℚ) (272912198471,272912198481) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (8204861/8388608:ℚ) (9655055290119,9655055290124) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (8048067/8388608:ℚ) (9364257390081,9364257390088) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (1389117/8388608:ℚ) (578391407818,578391407832) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw38,pw31,![pw43,pw44,pw45,pw46]⟩

private def pw47 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.1)

private def pw48 := cornerPower qLo qHi (5993635/33554432:ℚ) (652159141033,652159141048) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (31159459/33554432:ℚ) (8892576973615,8892576973625) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (31755101/33554432:ℚ) (9163506966577,9163506966586) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (10187939/33554432:ℚ) (1511898639888,1511898639910) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw47,pw13,![pw48,pw49,pw50,pw51]⟩

private def pw52 := cornerPower qLo qHi (1301625/16777216:ℚ) (173908464245,173908464253) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (15981689/16777216:ℚ) (9258949090451,9258949090459) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (15475591/16777216:ℚ) (8798551103970,8798551103981) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (3398777/16777216:ℚ) (796143584533,796143584550) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw47,pw31,![pw52,pw53,pw54,pw55]⟩

private def pw56 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.1)

private def pw57 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-7/8:ℚ) pw57.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw57 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw58 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.1)

private def pw59 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap4Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw59.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw59 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw60 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def pw61 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (HlawkaLower.criticalCornerPowers.2.1.2.2.1)

private def shift_000101001 : Fin 3 → ℚ := ![(29501/131072:ℚ), (4614129/16777216:ℚ), (-684261/2097152:ℚ)]

private def mixed_000101001 : ℚ := (21749/65536:ℚ)

private def form_000101001 : CornerBilinear := cornerBilinearOf 1 shift_000101001 mixed_000101001

private theorem check_000101001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000101001) (cross:=mixed_000101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000101001) (ps:=profiles) box_000101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt8 pt9 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw60,pw35,pw35,pw61] (by decide +kernel) (gx:=gap3Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private theorem check_00010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010100 :=
  adaptiveCornerCheck_split box_00010100 false check_000101000 check_000101001

private def box_00010101 : RayRectangle := box_0001010.half false true

private def pw62 := cornerPower qLo qHi (242157/8388608:ℚ) (36291342204,36291342209) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (7582189/8388608:ℚ) (8519764774484,8519764774496) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (7097875/8388608:ℚ) (7673485180003,7673485180019) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (2339309/8388608:ℚ) (1321223038751,1321223038772) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw22,pw31,![pw62,pw63,pw64,pw65]⟩

private def gap5Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw32.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw66 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (HlawkaLower.criticalCornerPowers.2.1.1)

private def pw67 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_00010101 : Fin 3 → ℚ := ![(194631/524288:ℚ), (6759685/16777216:ℚ), (918725/2097152:ℚ)]

private def mixed_00010101 : ℚ := (157997/131072:ℚ)

private def form_00010101 : CornerBilinear := cornerBilinearOf 1 shift_00010101 mixed_00010101

private theorem check_00010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010101) (cross:=mixed_00010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010101) (ps:=profiles) box_00010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt10 pt6 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw66,pw16,pw16,pw67] (by decide +kernel) (gx:=gap5Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private theorem check_0001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010 :=
  adaptiveCornerCheck_split box_0001010 false check_00010100 check_00010101

private def box_0001011 : RayRectangle := box_000101.half true true

private def box_00010110 : RayRectangle := box_0001011.half false false

private def box_000101100 : RayRectangle := box_00010110.half true false

private def box_0001011000 : RayRectangle := box_000101100.half false false

private theorem check_0001011000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011000 :=
  adaptiveCornerCheck_omitted (r:=box_0001011000) (main:=1) ![⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (2962962962958,2962962963027),
    (1975308641971,1975308642033)⟩,⟨(370370370368,370370370380),
    (3756064194031,3756064194101),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001011001 : RayRectangle := box_000101100.half false true

private def pw68 := cornerPower qLo qHi (57375/1048576:ℚ) (99993537802,99993537808) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (1040415/1048576:ℚ) (9876924489034,9876924489038) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (991201/1048576:ℚ) (9146741349345,9146741349354) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (122911/1048576:ℚ) (334491735379,334491735390) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw38,pw58,![pw68,pw69,pw70,pw71]⟩

private def pw72 := cornerPower qLo qHi (129727/4194304:ℚ) (40484968478,40484968483) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (4061887/4194304:ℚ) (9504257535952,9504257535958) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (3802433/4194304:ℚ) (8560186716120,8560186716132) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (654015/4194304:ℚ) (525800306261,525800306275) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw47,pw58,![pw72,pw73,pw74,pw75]⟩

private def pw76 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.1)

private def gap6Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw76.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw76 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0001011001 : Fin 3 → ℚ := ![(154137/524288:ℚ), (2942685/8388608:ℚ), (146745/524288:ℚ)]

private def mixed_0001011001 : ℚ := (28941/32768:ℚ)

private def form_0001011001 : CornerBilinear := cornerBilinearOf 1 shift_0001011001 mixed_0001011001

private theorem check_0001011001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001011001) (cross:=mixed_0001011001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001011001) (ps:=profiles) box_0001011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt12 pt10 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw59,pw35,pw16,pw60] (by decide +kernel) (gx:=gap3Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_000101100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101100 :=
  adaptiveCornerCheck_split box_000101100 false check_0001011000 check_0001011001

private def box_000101101 : RayRectangle := box_00010110.half true true

private def box_0001011010 : RayRectangle := box_000101101.half false false

private theorem check_0001011010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011010 :=
  adaptiveCornerCheck_omitted (r:=box_0001011010) (main:=1) ![⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(41152263373,41152263377),
    (1975308641971,1975308642033),
    (0,0)⟩,⟨(123456790122,123456790128),
    (2962962962958,2962962963027),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001011011 : RayRectangle := box_000101101.half false true

private def box_00010110110 : RayRectangle := box_0001011011.half true false

private theorem check_00010110110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010110110 :=
  adaptiveCornerCheck_omitted (r:=box_00010110110) (main:=1) ![⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(78251337374,78251337380),
    (1975308641971,1975308642033),
    (1316872427980,1316872428031)⟩,⟨(446386514298,446386514310),
    (3756064194031,3756064194101),
    (2504042796019,2504042796085)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010110111 : RayRectangle := box_0001011011.half true true

private theorem check_00010110111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010110111 :=
  adaptiveCornerCheck_omitted (r:=box_00010110111) (main:=1) ![⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(13717421123,13717421127),
    (1316872427980,1316872428031),
    (0,0)⟩,⟨(299723761657,299723761667),
    (3376097236044,3376097236114),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001011011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011011 :=
  adaptiveCornerCheck_split box_0001011011 true check_00010110110 check_00010110111

private theorem check_000101101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101101 :=
  adaptiveCornerCheck_split box_000101101 false check_0001011010 check_0001011011

private theorem check_00010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010110 :=
  adaptiveCornerCheck_split box_00010110 true check_000101100 check_000101101

private def box_00010111 : RayRectangle := box_0001011.half false true

private def box_000101110 : RayRectangle := box_00010111.half true false

private def pw77 := cornerPower qLo qHi (44001/8388608:ℚ) (2431784865,2431784868) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (7820319/8388608:ℚ) (8947741596916,8947741596926) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (6859745/8388608:ℚ) (7269472871025,7269472871044) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (2053151/8388608:ℚ) (1074388973166,1074388973185) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw22,pw58,![pw77,pw78,pw79,pw80]⟩

private def pw81 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (HlawkaLower.criticalCornerPowers.2.1.2.1)

private def pw82 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.1)

private def pw83 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def shift_000101110 : Fin 3 → ℚ := ![(652067/1048576:ℚ), (1337309/2097152:ℚ), (607189/262144:ℚ)]

private def mixed_000101110 : ℚ := (210401/65536:ℚ)

private def form_000101110 : CornerBilinear := cornerBilinearOf 1 shift_000101110 mixed_000101110

private theorem check_000101110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000101110) (cross:=mixed_000101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000101110) (ps:=profiles) box_000101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt13 pt11 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw16,pw82,pw83] (by decide +kernel) (gx:=gap5Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_000101111 : RayRectangle := box_00010111.half true true

private def box_0001011110 : RayRectangle := box_000101111.half false false

private def box_00010111100 : RayRectangle := box_0001011110.half true false

private def pw84 := cornerPower qLo qHi (344105/33554432:ℚ) (7037464520,7037464523) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (32849961/33554432:ℚ) (9669288486957,9669288486963) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (30064599/33554432:ℚ) (8402452075391,8402452075404) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (4538409/33554432:ℚ) (419673222152,419673222164) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw47,pw56,![pw84,pw85,pw86,pw87]⟩

private def pw88 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw89 := cornerPower qLo qHi (311749/33554432:ℚ) (6017881791,6017881794) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (31769029/33554432:ℚ) (9169878026235,9169878026244) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (29048379/33554432:ℚ) (7956773315692,7956773315707) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (6603205/33554432:ℚ) (760368685769,760368685786) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw88,pw58,![pw89,pw90,pw91,pw92]⟩

private def pw93 := cornerPower qLo qHi (71385/16777216:ℚ) (1745319405,1745319408) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (16181543/16777216:ℚ) (9443133845064,9443133845071) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (14227161/16777216:ℚ) (7700413915349,7700413915365) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (3074343/16777216:ℚ) (679100463778,679100463793) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw88,pw56,![pw93,pw94,pw95,pw96]⟩

private def pw97 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def gap7Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-13/16:ℚ) pw97.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw97 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw98 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.1)

private def pw99 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.1)

private def gap8Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw99.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw99 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00010111100 : Fin 3 → ℚ := ![(800893/1048576:ℚ), (810003/1048576:ℚ), (3179265/524288:ℚ)]

private def mixed_00010111100 : ℚ := (29899/4096:ℚ)

private def form_00010111100 : CornerBilinear := cornerBilinearOf 1 shift_00010111100 mixed_00010111100

private theorem check_00010111100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010111100) (cross:=mixed_00010111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010111100) (ps:=profiles) box_00010111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt15 pt16 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw99,pw35,pw82,pw60] (by decide +kernel) (gx:=gap7Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private def box_00010111101 : RayRectangle := box_0001011110.half true true

private def box_000101111010 : RayRectangle := box_00010111101.half false false

private theorem check_000101111010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101111010 :=
  adaptiveCornerCheck_omitted (r:=box_000101111010) (main:=1) ![⟨(7864698390614,7864698390629),
    (9248618931175,9248618931191),
    (9053944576526,9053944576545)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(13717421123,13717421127),
    (1316872427980,1316872428031),
    (0,0)⟩,⟨(527515193131,527515193144),
    (3756064194031,3756064194101),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000101111011 : RayRectangle := box_00010111101.half false true

private def pw100 := cornerPower qLo qHi (27/32:ℚ) (7639265736443,7639265736460) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (52197/33554432:ℚ) (354209257,354209260) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (32558053/33554432:ℚ) (9533459317698,9533459317704) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (29307931/33554432:ℚ) (8069750448850,8069750448865) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (5295077/33554432:ℚ) (535863350645,535863350658) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw100,pw56,![pw101,pw102,pw103,pw104]⟩

private def pw105 := cornerPower qLo qHi (0:ℚ) (0,0) (HlawkaLower.criticalCornerPowers.1.2.2.1)

private def pw106 := cornerPower qLo qHi (427303/33554432:ℚ) (9919138432,9919138435) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (33127129/33554432:ℚ) (9798914128066,9798914128070) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (28738855/33554432:ℚ) (7822814656441,7822814656457) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (4815577/33554432:ℚ) (461015622863,461015622876) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw100,pw105,![pw106,pw107,pw108,pw109]⟩

private def pw110 := cornerPower qLo qHi (793701/33554432:ℚ) (26466933682,26466933686) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (32760731/33554432:ℚ) (9627693188410,9627693188416) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (28056677/33554432:ℚ) (7530551178555,7530551178572) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (5497755/33554432:ℚ) (568734679288,568734679301) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw88,pw105,![pw110,pw111,pw112,pw113]⟩

private def gap9Cap : ℚ := cornerBlendUpper qHi (-27/32:ℚ) (-13/16:ℚ) pw97.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-27/32:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw97 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap10Cap : ℚ := 4*(pw98.cert.values.hi)

private theorem gap10 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_uniform pw98 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_000101111011 : Fin 3 → ℚ := ![(78945/262144:ℚ), (6457167/16777216:ℚ), (-4583849/524288:ℚ)]

private def mixed_000101111011 : ℚ := (-171431/16384:ℚ)

private def form_000101111011 : CornerBilinear := cornerBilinearOf 1 shift_000101111011 mixed_000101111011

private theorem check_000101111011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000101111011) (cross:=mixed_000101111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000101111011) (ps:=profiles) box_000101111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt19 pt17 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw99,pw35,pw57,pw66] (by decide +kernel) (gx:=gap9Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_00010111101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010111101 :=
  adaptiveCornerCheck_split box_00010111101 false check_000101111010 check_000101111011

private theorem check_0001011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011110 :=
  adaptiveCornerCheck_split box_0001011110 true check_00010111100 check_00010111101

private def box_0001011111 : RayRectangle := box_000101111.half false true

private def pw114 := cornerPower qLo qHi (1598049/33554432:ℚ) (80246536530,80246536535) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (31956383/33554432:ℚ) (9255737738274,9255737738281) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (26763873/33554432:ℚ) (6988037172242,6988037172262) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (6790559/33554432:ℚ) (794845464976,794845464993) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw22,pw105,![pw114,pw115,pw116,pw117]⟩

private def gap11Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-3/4:ℚ) pw32.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap12Cap : ℚ := 4*(pw56.cert.values.hi)

private theorem gap12 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_uniform pw56 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0001011111 : Fin 3 → ℚ := ![(61057/262144:ℚ), (5526991/16777216:ℚ), (-4172609/1048576:ℚ)]

private def mixed_0001011111 : ℚ := (-316595/65536:ℚ)

private def form_0001011111 : CornerBilinear := cornerBilinearOf 1 shift_0001011111 mixed_0001011111

private theorem check_0001011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001011111) (cross:=mixed_0001011111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001011111) (ps:=profiles) box_0001011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt20 pt14 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw76,pw35,pw57,pw33] (by decide +kernel) (gx:=gap11Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private theorem check_000101111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101111 :=
  adaptiveCornerCheck_split box_000101111 false check_0001011110 check_0001011111

private theorem check_00010111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010111 :=
  adaptiveCornerCheck_split box_00010111 true check_000101110 check_000101111

private theorem check_0001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011 :=
  adaptiveCornerCheck_split box_0001011 false check_00010110 check_00010111

private theorem check_000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101 :=
  adaptiveCornerCheck_split box_000101 true check_0001010 check_0001011

private theorem check_00010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010 :=
  adaptiveCornerCheck_split box_00010 true check_000100 check_000101

private def box_00011 : RayRectangle := box_0001.half false true

private def box_000110 : RayRectangle := box_00011.half true false

private def pw118 := cornerPower qLo qHi (141355/8388608:ℚ) (15461841633,15461841637) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (6432811/8388608:ℚ) (6565549594680,6565549594702) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (6150101/8388608:ℚ) (6114133629900,6114133629923) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (4335659/8388608:ℚ) (3513133213684,3513133213712) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw118,pw119,pw120,pw121]⟩

private def gap13Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw122 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw123 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.1)

private def shift_000110 : Fin 3 → ℚ := ![(941845/4194304:ℚ), (1042885/4194304:ℚ), (-1010797/2097152:ℚ)]

private def mixed_000110 : ℚ := (56285/262144:ℚ)

private def form_000110 : CornerBilinear := cornerBilinearOf 1 shift_000110 mixed_000110

private theorem check_000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000110) (cross:=mixed_000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000110) (ps:=profiles) box_000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt6 pt3 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw122,pw57,pw82,pw123] (by decide +kernel) (gx:=gap13Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_000111 : RayRectangle := box_00011.half true true

private def pw124 := cornerPower qLo qHi (1366953/8388608:ℚ) (563832990467,563832990481) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (7021655/8388608:ℚ) (7543293259385,7543293259402) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (5561257/8388608:ℚ) (5212635441023,5212635441049) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (2827351/8388608:ℚ) (1784046159121,1784046159145) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw3,pw105,![pw124,pw125,pw126,pw127]⟩

private def gap14Cap : ℚ := 4*(pw31.cert.values.hi)

private theorem gap14 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_uniform pw31 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw128 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_000111 : Fin 3 → ℚ := ![(324541/4194304:ℚ), (1784939/8388608:ℚ), (-327907/524288:ℚ)]

private def mixed_000111 : ℚ := (-98041/262144:ℚ)

private def form_000111 : CornerBilinear := cornerBilinearOf 1 shift_000111 mixed_000111

private theorem check_000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000111) (cross:=mixed_000111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000111) (ps:=profiles) box_000111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt21 pt22 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw66,pw16,pw15,pw128] (by decide +kernel) (gx:=gap13Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_00011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011 :=
  adaptiveCornerCheck_split box_00011 true check_000110 check_000111

private theorem check_0001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001 :=
  adaptiveCornerCheck_split box_0001 false check_00010 check_00011

private theorem check_000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_split box_000 true check_0000 check_0001

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half true false

private def box_00100 : RayRectangle := box_0010.half false false

private def box_001000 : RayRectangle := box_00100.half true false

private def box_0010000 : RayRectangle := box_001000.half true false

private def box_00100000 : RayRectangle := box_0010000.half false false

private def box_001000000 : RayRectangle := box_00100000.half true false

private theorem check_001000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000000 :=
  adaptiveCornerCheck_omitted (r:=box_001000000) (main:=1) ![⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(41152263373,41152263377),
    (0,0),
    (1975308641971,1975308642033)⟩,⟨(41152263373,41152263377),
    (2962962962958,2962962963027),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001000001 : RayRectangle := box_00100000.half true true

private theorem check_001000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000001 :=
  adaptiveCornerCheck_omitted (r:=box_001000001) (main:=1) ![⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(41152263373,41152263377),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000 :=
  adaptiveCornerCheck_split box_00100000 true check_001000000 check_001000001

private def box_00100001 : RayRectangle := box_0010000.half false true

private def box_001000010 : RayRectangle := box_00100001.half true false

private def box_0010000100 : RayRectangle := box_001000010.half false false

private def box_00100001000 : RayRectangle := box_0010000100.half true false

private theorem check_00100001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100001000 :=
  adaptiveCornerCheck_omitted (r:=box_00100001000) (main:=1) ![⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(13717421123,13717421127),
    (0,0),
    (1316872427980,1316872428031)⟩,⟨(446386514298,446386514310),
    (3756064194031,3756064194101),
    (2504042796019,2504042796085)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00100001001 : RayRectangle := box_0010000100.half true true

private theorem check_00100001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100001001 :=
  adaptiveCornerCheck_omitted (r:=box_00100001001) (main:=1) ![⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(299723761657,299723761667),
    (3376097236044,3376097236114),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000100 :=
  adaptiveCornerCheck_split box_0010000100 true check_00100001000 check_00100001001

private def box_0010000101 : RayRectangle := box_001000010.half false true

private def box_00100001010 : RayRectangle := box_0010000101.half true false

private def pw129 := cornerPower qLo qHi (192975/4194304:ℚ) (75971964617,75971964622) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (4132401/4194304:ℚ) (9767089991698,9767089991703) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (3469775/4194304:ℚ) (7403971214218,7403971214236) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (593457/4194304:ℚ) (450752215825,450752215837) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw88,pw56,![pw129,pw130,pw131,pw132]⟩

private def pw133 := cornerPower qLo qHi (2397459/33554432:ℚ) (152628287085,152628287093) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (32205549/33554432:ℚ) (9370381231468,9370381231475) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (26514707/33554432:ℚ) (6885205164457,6885205164477) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (5991149/33554432:ℚ) (651730463505,651730463520) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw22,pw56,![pw133,pw134,pw135,pw136]⟩

private def gap15Cap : ℚ := 4*(pw98.cert.values.hi)

private theorem gap15 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_uniform pw98 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw137 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_00100001010 : Fin 3 → ℚ := ![(61057/262144:ℚ), (5526991/16777216:ℚ), (-433427/262144:ℚ)]

private def mixed_00100001010 : ℚ := (-49311/32768:ℚ)

private def form_00100001010 : CornerBilinear := cornerBilinearOf 1 shift_00100001010 mixed_00100001010

private theorem check_00100001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100001010) (cross:=mixed_00100001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100001010) (ps:=profiles) box_00100001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt24 pt21 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw35,pw137,pw60] (by decide +kernel) (gx:=gap11Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_00100001011 : RayRectangle := box_0010000101.half true true

private def pw138 := cornerPower qLo qHi (2338081/33554432:ℚ) (146680437073,146680437080) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (33313503/33554432:ℚ) (9886435066046,9886435066050) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (27503905/33554432:ℚ) (7296754246403,7296754246421) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (3953375/33554432:ℚ) (337221727492,337221727502) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw88,pw58,![pw138,pw139,pw140,pw141]⟩

private def pw142 := cornerPower qLo qHi (3223195/33554432:ℚ) (243982572626,243982572635) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (32428389/33554432:ℚ) (9473352456585,9473352456591) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (26291867/33554432:ℚ) (6793715490165,6793715490186) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (5165413/33554432:ℚ) (515214884883,515214884897) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw22,pw58,![pw142,pw143,pw144,pw145]⟩

private def gap16Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw99.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw99 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00100001011 : Fin 3 → ℚ := ![(56593/262144:ℚ), (5339045/16777216:ℚ), (-169727/131072:ℚ)]

private def mixed_00100001011 : ℚ := (-31455/32768:ℚ)

private def form_00100001011 : CornerBilinear := cornerBilinearOf 1 shift_00100001011 mixed_00100001011

private theorem check_00100001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100001011) (cross:=mixed_00100001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100001011) (ps:=profiles) box_00100001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt26 pt25 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw59,pw35,pw137,pw66] (by decide +kernel) (gx:=gap11Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_0010000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000101 :=
  adaptiveCornerCheck_split box_0010000101 true check_00100001010 check_00100001011

private theorem check_001000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000010 :=
  adaptiveCornerCheck_split box_001000010 false check_0010000100 check_0010000101

private def box_001000011 : RayRectangle := box_00100001.half true true

private theorem check_001000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000011 :=
  adaptiveCornerCheck_omitted (r:=box_001000011) (main:=1) ![⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(234754012125,234754012134),
    (3756064194031,3756064194101),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100001 :=
  adaptiveCornerCheck_split box_00100001 true check_001000010 check_001000011

private theorem check_0010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000 :=
  adaptiveCornerCheck_split box_0010000 false check_00100000 check_00100001

private def box_0010001 : RayRectangle := box_001000.half true true

private def box_00100010 : RayRectangle := box_0010001.half false false

private def pw146 := cornerPower qLo qHi (2205215/33554432:ℚ) (133690483443,133690483450) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (35543521/33554432:ℚ) (10955716695265,10955716695274) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (31565343/33554432:ℚ) (9076869257414,9076869257423) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw0,pw31,![pw146,pw147,pw148,pw146]⟩

private def pw149 := cornerPower qLo qHi (1387087/8388608:ℚ) (577052309908,577052309922) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (9098673/8388608:ℚ) (11374449980996,11374449981009) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (7678543/8388608:ℚ) (8692003233715,8692003233726) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw149,pw150,pw151,pw149]⟩

private def pw152 := cornerPower qLo qHi (3920291/33554432:ℚ) (332759836018,332759836029) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (33828445/33554432:ℚ) (10129740379247,10129740379251) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (29086115/33554432:ℚ) (7973162407544,7973162407560) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (274013/33554432:ℚ) (4904921034,4904921037) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw47,pw31,![pw152,pw153,pw154,pw155]⟩

private def pw156 := cornerPower qLo qHi (7387635/33554432:ℚ) (908431478620,908431478638) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (34555405/33554432:ℚ) (10476923748880,10476923748887) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (28359155/33554432:ℚ) (7659634033915,7659634033932) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (3193331/33554432:ℚ) (240409357469,240409357478) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw47,pw13,![pw156,pw157,pw158,pw159]⟩

private def gap17Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-7/8:ℚ) pw57.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw57 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap18Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw59.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw59 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw160 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_00100010 : Fin 3 → ℚ := ![(506287/2097152:ℚ), (2594107/8388608:ℚ), (-2239669/2097152:ℚ)]

private def mixed_00100010 : ℚ := (-124211/262144:ℚ)

private def form_00100010 : CornerBilinear := cornerBilinearOf 1 shift_00100010 mixed_00100010

private theorem check_00100010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100010) (cross:=mixed_00100010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100010) (ps:=profiles) box_00100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt29 pt30 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw33,pw160,pw16,pw66] (by decide +kernel) (gx:=gap17Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_00100011 : RayRectangle := box_0010001.half false true

private theorem check_00100011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100011 :=
  adaptiveCornerCheck_omitted (r:=box_00100011) (main:=1) ![⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(0,0),
    (2962962962958,2962962963027),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010001 :=
  adaptiveCornerCheck_split box_0010001 false check_00100010 check_00100011

private theorem check_001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000 :=
  adaptiveCornerCheck_split box_001000 true check_0010000 check_0010001

private def box_001001 : RayRectangle := box_00100.half true true

private def box_0010010 : RayRectangle := box_001001.half false false

private def pw161 := cornerPower qLo qHi (791987/2097152:ℚ) (2136488537667,2136488537693) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (2353741/2097152:ℚ) (12007489355404,12007489355422) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (1840563/2097152:ℚ) (8131404377440,8131404377455) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw161,pw162,pw163,pw161]⟩

private def pw164 := cornerPower qLo qHi (14625841/33554432:ℚ) (2681738882947,2681738882973) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (35705807/33554432:ℚ) (11035105562934,11035105562945) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (27208753/33554432:ℚ) (7173036277405,7173036277424) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (10431537/33554432:ℚ) (1569594647214,1569594647237) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw47,pw3,![pw164,pw165,pw166,pw167]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw33.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw33 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw168 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.1)

private def pw169 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def shift_0010010 : Fin 3 → ℚ := ![(372627/2097152:ℚ), (284757/1048576:ℚ), (-961809/1048576:ℚ)]

private def mixed_0010010 : ℚ := (-57381/262144:ℚ)

private def form_0010010 : CornerBilinear := cornerBilinearOf 1 shift_0010010 mixed_0010010

private theorem check_0010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010010) (cross:=mixed_0010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010010) (ps:=profiles) box_0010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt32 pt31 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw168,pw17,pw82,pw169] (by decide +kernel) (gx:=gap17Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_0010011 : RayRectangle := box_001001.half false true

private theorem check_0010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010011 :=
  adaptiveCornerCheck_omitted (r:=box_0010011) (main:=1) ![⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(704262036380,704262036395),
    (0,0),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001 :=
  adaptiveCornerCheck_split box_001001 false check_0010010 check_0010011

private theorem check_00100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100 :=
  adaptiveCornerCheck_split box_00100 true check_001000 check_001001

private def box_00101 : RayRectangle := box_0010.half false true

private def box_001010 : RayRectangle := box_00101.half true false

private def box_0010100 : RayRectangle := box_001010.half false false

private def box_00101000 : RayRectangle := box_0010100.half true false

private def box_001010000 : RayRectangle := box_00101000.half true false

private def pw170 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw171 := cornerPower qLo qHi (838243/8388608:ℚ) (259734934828,259734934838) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (7550365/8388608:ℚ) (8463157404678,8463157404691) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (6081123/8388608:ℚ) (6005802557828,6005802557852) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (2307485/8388608:ℚ) (1292848582180,1292848582200) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw170,pw105,![pw171,pw172,pw173,pw174]⟩

private def pw175 := cornerPower qLo qHi (5069909/33554432:ℚ) (500198585940,500198585953) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (30581675/33554432:ℚ) (8632648211892,8632648211903) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (23944277/33554432:ℚ) (5857693667172,5857693667197) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (7513003/33554432:ℚ) (932986350560,932986350578) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw170,pw58,![pw175,pw176,pw177,pw178]⟩

private def pw179 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.1)

private def gap20Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-5/8:ℚ) pw179.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw179 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap21Cap : ℚ := 4*(pw56.cert.values.hi)

private theorem gap21 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_uniform pw56 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw180 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (HlawkaLower.criticalCornerPowers.2.2.1.2.1)

private def shift_001010000 : Fin 3 → ℚ := ![(342229/2097152:ℚ), (4649629/16777216:ℚ), (-281829/262144:ℚ)]

private def mixed_001010000 : ℚ := (-91791/131072:ℚ)

private def form_001010000 : CornerBilinear := cornerBilinearOf 1 shift_001010000 mixed_001010000

private theorem check_001010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001010000) (cross:=mixed_001010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001010000) (ps:=profiles) box_001010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt27 pt34 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw180,pw16,pw97,pw83] (by decide +kernel) (gx:=gap20Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_001010001 : RayRectangle := box_00101000.half true true

private def pw181 := cornerPower qLo qHi (1231483/8388608:ℚ) (477872239270,477872239283) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (8205701/8388608:ℚ) (9656622022497,9656622022503) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (6474363/8388608:ℚ) (6632893795648,6632893795669) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (865669/8388608:ℚ) (273332454859,273332454869) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw22,pw31,![pw181,pw182,pw183,pw184]⟩

private def pw185 := cornerPower qLo qHi (6830353/33554432:ℚ) (802240783802,802240783819) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (30918383/33554432:ℚ) (8783777757976,8783777757987) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (23607569/33554432:ℚ) (5727675527346,5727675527370) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (5752559/33554432:ℚ) (611075619129,611075619144) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw170,pw31,![pw185,pw186,pw187,pw188]⟩

private def gap22Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw76.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw76 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001010001 : Fin 3 → ℚ := ![(308145/2097152:ℚ), (1130679/4194304:ℚ), (-1000403/1048576:ℚ)]

private def mixed_001010001 : ℚ := (-57707/131072:ℚ)

private def form_001010001 : CornerBilinear := cornerBilinearOf 1 shift_001010001 mixed_001010001

private theorem check_001010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001010001) (cross:=mixed_001010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001010001) (ps:=profiles) box_001010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt36 pt35 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw60,pw35,pw97,pw33] (by decide +kernel) (gx:=gap20Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private theorem check_00101000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00101000 :=
  adaptiveCornerCheck_split box_00101000 true check_001010000 check_001010001

private def box_00101001 : RayRectangle := box_0010100.half true true

private theorem check_00101001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00101001 :=
  adaptiveCornerCheck_omitted (r:=box_00101001) (main:=1) ![⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(370370370368,370370370380),
    (4444444444440,4444444444509),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010100 :=
  adaptiveCornerCheck_split box_0010100 true check_00101000 check_00101001

private def box_0010101 : RayRectangle := box_001010.half false true

private def pw189 := cornerPower qLo qHi (10433759/33554432:ℚ) (1570124590394,1570124590417) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (31509281/33554432:ℚ) (9051331225177,9051331225186) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (23016671/33554432:ℚ) (5502118492211,5502118492236) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (2149153/33554432:ℚ) (128343802308,128343802315) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw170,pw13,![pw189,pw190,pw191,pw192]⟩

private def pw193 := cornerPower qLo qHi (3113763/8388608:ℚ) (2078860036676,2078860036700) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (7371997/8388608:ℚ) (8148470064810,8148470064824) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (5210915/8388608:ℚ) (4701840956275,4701840956302) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (1080541/8388608:ℚ) (388424187631,388424187643) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw193,pw194,pw195,pw196]⟩

private def gap23Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap24Cap : ℚ := 4*(pw31.cert.values.hi)

private theorem gap24 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_uniform pw31 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0010101 : Fin 3 → ℚ := ![(-2211/262144:ℚ), (712511/4194304:ℚ), (-604687/1048576:ℚ)]

private def mixed_0010101 : ℚ := (93547/524288:ℚ)

private def form_0010101 : CornerBilinear := cornerBilinearOf 1 shift_0010101 mixed_0010101

private theorem check_0010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010101) (cross:=mixed_0010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010101) (ps:=profiles) box_0010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt38 pt23 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw67,pw16,pw32,pw122] (by decide +kernel) (gx:=gap23Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private theorem check_001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001010 :=
  adaptiveCornerCheck_split box_001010 false check_0010100 check_0010101

private def box_001011 : RayRectangle := box_00101.half true true

private def box_0010110 : RayRectangle := box_001011.half false false

private theorem check_0010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010110 :=
  adaptiveCornerCheck_omitted (r:=box_0010110) (main:=1) ![⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(123456790122,123456790128),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010111 : RayRectangle := box_001011.half false true

private theorem check_0010111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010111 :=
  adaptiveCornerCheck_omitted (r:=box_0010111) (main:=1) ![⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(123456790122,123456790128),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001011 :=
  adaptiveCornerCheck_split box_001011 false check_0010110 check_0010111

private theorem check_00101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00101 :=
  adaptiveCornerCheck_split box_00101 true check_001010 check_001011

private theorem check_0010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_split box_0010 false check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private def box_001100 : RayRectangle := box_00110.half false false

private def pw197 := cornerPower qLo qHi (13778363/16777216:ℚ) (7318977353746,7318977353764) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (19776069/16777216:ℚ) (12977712149594,12977712149619) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw197,pw198,pw197,pw197]⟩

private def pw199 := cornerPower qLo qHi (3707925/4194304:ℚ) (8225429798638,8225429798652) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (4680683/4194304:ℚ) (11899326828436,11899326828453) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (3183637/4194304:ℚ) (6459848867613,6459848867635) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw47,pw0,![pw199,pw200,pw201,pw201]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw202 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.1)

private def shift_001100 : Fin 3 → ℚ := ![(18483/131072:ℚ), (2289483/8388608:ℚ), (-3858663/4194304:ℚ)]

private def mixed_001100 : ℚ := (-152625/1048576:ℚ)

private def form_001100 : CornerBilinear := cornerBilinearOf 1 shift_001100 mixed_001100

private theorem check_001100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001100) (cross:=mixed_001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001100) (ps:=profiles) box_001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt40 pt33 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw202,pw15,pw137] (by decide +kernel) (gx:=gap17Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private def box_001101 : RayRectangle := box_00110.half false true

private def box_0011010 : RayRectangle := box_001101.half true false

private theorem check_0011010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0011010 :=
  adaptiveCornerCheck_omitted (r:=box_0011010) (main:=1) ![⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4747636738191,4747636738218),
    (6666666666663,6666666666715),
    (8451144436577,8451144436606)⟩,⟨(2697513854924,2697513854951),
    (4444444444440,4444444444509),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0011011 : RayRectangle := box_001101.half true true

private theorem check_0011011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0011011 :=
  adaptiveCornerCheck_omitted (r:=box_0011011) (main:=1) ![⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (6666666666663,6666666666715),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001101 :=
  adaptiveCornerCheck_split box_001101 true check_0011010 check_0011011

private theorem check_00110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_split box_00110 false check_001100 check_001101

private def box_00111 : RayRectangle := box_0011.half false true

private def box_001110 : RayRectangle := box_00111.half false false

private theorem check_001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001110 :=
  adaptiveCornerCheck_omitted (r:=box_001110) (main:=1) ![⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(2697513854924,2697513854951),
    (2962962962958,2962962963027),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001111 : RayRectangle := box_00111.half false true

private theorem check_001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001111 :=
  adaptiveCornerCheck_omitted (r:=box_001111) (main:=1) ![⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(1582545579396,1582545579418),
    (0,0),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00111 :=
  adaptiveCornerCheck_split box_00111 false check_001110 check_001111

private theorem check_0011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0011 :=
  adaptiveCornerCheck_split box_0011 false check_00110 check_00111

private theorem check_001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001 :=
  adaptiveCornerCheck_split box_001 true check_0010 check_0011

private theorem check_00 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_split box_00 true check_000 check_001

private def box_01 : RayRectangle := box_0.half false true

private def box_010 : RayRectangle := box_01.half true false

private def pw203 := cornerPower qLo qHi (7227783/16777216:ℚ) (2632423570587,2632423570614) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (9549433/16777216:ℚ) (4093479468137,4093479468164) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (24004999/16777216:ℚ) (17643766957502,17643766957572) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw105,pw0,![pw203,pw203,pw204,pw205]⟩

private def pw206 := cornerPower qLo qHi (6801425/16777216:ℚ) (2390586881285,2390586881311) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (9975791/16777216:ℚ) (4386912457468,4386912457495) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw105,pw105,![pw206,pw207,pw206,pw207]⟩

private def gap26Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap26 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap27Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap27 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw208 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (HlawkaLower.criticalCornerPowers.2.2.1.1)

private def pw209 := cornerPower (2-qHi) (2-qLo) (16/23:ℚ) (8601750288023,8601750288059) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.1)

private def shift_010 : Fin 3 → ℚ := ![(126785/4194304:ℚ), (1587183/8388608:ℚ), (-705075/1048576:ℚ)]

private def mixed_010 : ℚ := (-664575/8388608:ℚ)

private def form_010 : CornerBilinear := cornerBilinearOf 1 shift_010 mixed_010

private theorem check_010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010) (cross:=mixed_010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010) (ps:=profiles) box_010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt23 pt42 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw208,pw137,pw57,pw209] (by decide +kernel) (gx:=gap26Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def pw210 := cornerPower qLo qHi (19933831/33554432:ℚ) (4380727874721,4380727874748) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (30397817/33554432:ℚ) (8550533812301,8550533812313) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (3156615/33554432:ℚ) (236043027951,236043027960) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw210,pw211,pw210,pw212]⟩

private def pw213 := cornerPower qLo qHi (9444097/33554432:ℚ) (1340714679253,1340714679274) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (24110335/33554432:ℚ) (5922211967380,5922211967404) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (17832705/33554432:ℚ) (3671774645646,3671774645674) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (15721727/33554432:ℚ) (3007126278123,3007126278150) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw13,pw105,![pw213,pw214,pw215,pw216]⟩

private def pw217 := cornerPower qLo qHi (12112811/16777216:ℚ) (5967157505673,5967157505696) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (13053013/16777216:ℚ) (6717762164359,6717762164380) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (7918507/16777216:ℚ) (3042151449018,3042151449045) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (470101/16777216:ℚ) (34617858310,34617858314) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw217,pw218,pw219,pw220]⟩

private def gap28Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap28 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw221 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.1)

private def shift_01100 : Fin 3 → ℚ := ![(218019/4194304:ℚ), (1678417/8388608:ℚ), (-6708423/8388608:ℚ)]

private def mixed_01100 : ℚ := (-157753/1048576:ℚ)

private def form_01100 : CornerBilinear := cornerBilinearOf 1 shift_01100 mixed_01100

private theorem check_01100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100) (cross:=mixed_01100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100) (ps:=profiles) box_01100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt44 pt45 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw32,pw15,pw221,pw34] (by decide +kernel) (gx:=gap2Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private def box_01101 : RayRectangle := box_0110.half true true

private def pw222 := cornerPower qLo qHi (8806589/8388608:ℚ) (10801174085660,10801174085669) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (7970627/8388608:ℚ) (9221847387018,9221847387026) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (4612285/8388608:ℚ) (3874969813296,3874969813324) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw222,pw223,pw224,pw224]⟩

private def pw225 := cornerPower qLo qHi (9925933/8388608:ℚ) (13056637314092,13056637314118) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (6851283/8388608:ℚ) (7255264960495,7255264960513) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (3634477/8388608:ℚ) (2656229407430,2656229407457) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw225,pw226,pw227,pw227]⟩

private def pw228 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.1)

private def shift_01101 : Fin 3 → ℚ := ![(44049/2097152:ℚ), (1961749/8388608:ℚ), (-7275087/8388608:ℚ)]

private def mixed_01101 : ℚ := (-185585/2097152:ℚ)

private def form_01101 : CornerBilinear := cornerBilinearOf 1 shift_01101 mixed_01101

private theorem check_01101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101) (cross:=mixed_01101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101) (ps:=profiles) box_01101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt47 pt46 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw202,pw16,pw179,pw228] (by decide +kernel) (gx:=gap2Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private theorem check_0110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_split box_0110 true check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half false true

private def pw229 := cornerPower qLo qHi (22152787/16777216:ℚ) (15535255766157,15535255766206) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (11401645/16777216:ℚ) (5421491315263,5421491315289) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (5375571/16777216:ℚ) (1646495300189,1646495300212) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw105,pw0,![pw229,pw230,pw231,pw231]⟩

private def gap29Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap29 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw232 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def shift_0111 : Fin 3 → ℚ := ![(35551/4194304:ℚ), (1587183/8388608:ℚ), (-3481377/4194304:ℚ)]

private def mixed_0111 : ℚ := (-443089/4194304:ℚ)

private def form_0111 : CornerBilinear := cornerBilinearOf 1 shift_0111 mixed_0111

private theorem check_0111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111) (cross:=mixed_0111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111) (ps:=profiles) box_0111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt48 pt43 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw232,pw137,pw228,pw179] (by decide +kernel) (gx:=gap14Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private theorem check_011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 false check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 true check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def pw233 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw234 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pt50 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw233,pw233,pw233,pw234]⟩

private def pw235 := cornerPower qLo qHi (8222183/4194304:ℚ) (29062147577618,29062147577829) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (166425/4194304:ℚ) (60085271892,60085271897) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw235,pw236,pw236,pw236]⟩

private def gap30Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap30 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw237 := cornerPower (2-qHi) (2-qLo) (32/63:ℚ) (7549181744902,7549181744960) (by decide +kernel)

private def pw238 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_1 : Fin 3 → ℚ := ![(-2399029/33554432:ℚ), (463053/4194304:ℚ), (-6301677/8388608:ℚ)]

private def mixed_1 : ℚ := (-6990319/33554432:ℚ)

private def form_1 : CornerBilinear := cornerBilinearOf 1 shift_1 mixed_1

private theorem check_1 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1) (cross:=mixed_1)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1) (ps:=profiles) box_1 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt49 pt50 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw237,pw221,pw37,pw238] (by decide +kernel) (gx:=gap29Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private theorem check_root : AdaptiveCornerCheck 1 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 6 → Fin 4 → ℚ := ![![(367/3960:ℚ), (1181/2640:ℚ), (3643/7920:ℚ), (0:ℚ)], ![(367/4000:ℚ), (3543/8000:ℚ), (3643/8000:ℚ), (1/100:ℚ)], ![(367/3960:ℚ), (2779/6336:ℚ), (14849/31680:ℚ), (0:ℚ)], ![(367/4000:ℚ), (2779/6400:ℚ), (14849/32000:ℚ), (1/100:ℚ)], ![(2659/31680:ℚ), (1181/2640:ℚ), (14849/31680:ℚ), (0:ℚ)], ![(2659/32000:ℚ), (3543/8000:ℚ), (14849/32000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(3643/7920:ℚ), (1181/2640:ℚ), (367/3960:ℚ)], ![(1905764399/4194304000:ℚ), (3727673593/8388608000:ℚ), (849405609/8388608000:ℚ)], ![(14849/31680:ℚ), (2779/6336:ℚ), (367/3960:ℚ)], ![(3878520561/8388608000:ℚ), (732122677/1677721600:ℚ), (424737027/4194304000:ℚ)], ![(14849/31680:ℚ), (1181/2640:ℚ), (2659/31680:ℚ)], ![(1939542223/4194304000:ℚ), (933166517/2097152000:ℚ), (388428743/4194304000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 6, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 1 x y) h := by
  have hX : box_root.horizontal.Contains x := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hx
  have hY : box_root.vertical.Contains y := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hy
  obtain ⟨h,H⟩ := check_root x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaExplicitHighZeroBox1010000Ray1
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    (let z : Fin 3 → ℝ := ![x, 1, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 12 → Fin 4 → ℚ := ![![(69/440:ℚ), (367/990:ℚ), (1871/3960:ℚ), (0:ℚ)], ![(621/4000:ℚ), (367/1000:ℚ), (1871/4000:ℚ), (1/100:ℚ)], ![(397/2640:ℚ), (2987/7920:ℚ), (1871/3960:ℚ), (0:ℚ)], ![(1191/8000:ℚ), (2987/8000:ℚ), (1871/4000:ℚ), (1/100:ℚ)], ![(41/288:ℚ), (2987/7920:ℚ), (2537/5280:ℚ), (0:ℚ)], ![(451/3200:ℚ), (2987/8000:ℚ), (7611/16000:ℚ), (1/100:ℚ)], ![(69/440:ℚ), (13/36:ℚ), (1909/3960:ℚ), (0:ℚ)], ![(621/4000:ℚ), (143/400:ℚ), (1909/4000:ℚ), (1/100:ℚ)], ![(1229/7920:ℚ), (13/36:ℚ), (1277/2640:ℚ), (0:ℚ)], ![(1229/8000:ℚ), (143/400:ℚ), (3831/8000:ℚ), (1/100:ℚ)], ![(41/288:ℚ), (5923/15840:ℚ), (1277/2640:ℚ), (0:ℚ)], ![(451/3200:ℚ), (5923/16000:ℚ), (3831/8000:ℚ), (1/100:ℚ)]]
      let A : Fin 12 → Fin 3 → ℚ := ![![(1871/3960:ℚ), (367/990:ℚ), (69/440:ℚ)], ![(3883027647/8388608000:ℚ), (1564553393/4194304000:ℚ), (1376473567/8388608000:ℚ)], ![(1871/3960:ℚ), (2987/7920:ℚ), (397/2640:ℚ)], ![(3883027557/8388608000:ℚ), (397823029/1048576000:ℚ), (1322996211/8388608000:ℚ)], ![(2537/5280:ℚ), (2987/7920:ℚ), (41/288:ℚ)], ![(3945336203/8388608000:ℚ), (3186223767/8388608000:ℚ), (125704803/838860800:ℚ)], ![(1909/3960:ℚ), (13/36:ℚ), (69/440:ℚ)], ![(3962718843/8388608000:ℚ), (19058847/52428800:ℚ), (1376473637/8388608000:ℚ)], ![(1277/2640:ℚ), (13/36:ℚ), (1229/7920:ℚ)], ![(3976297371/8388608000:ℚ), (609892141/1677721600:ℚ), (340712481/2097152000:ℚ)], ![(1277/2640:ℚ), (5923/15840:ℚ), (41/288:ℚ)], ![(3971115041/8388608000:ℚ), (3160304939/8388608000:ℚ), (62859401/419430400:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 12,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) ∧
    (let z : Fin 3 → ℝ := ![x, 1, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 10 → Fin 4 → ℚ := ![![(2179/15840:ℚ), (2059/5280:ℚ), (1871/3960:ℚ), (0:ℚ)], ![(2179/16000:ℚ), (6177/16000:ℚ), (1871/4000:ℚ), (1/100:ℚ)], ![(133/990:ℚ), (173/440:ℚ), (1871/3960:ℚ), (0:ℚ)], ![(133/1000:ℚ), (1557/4000:ℚ), (1871/4000:ℚ), (1/100:ℚ)], ![(247/1980:ℚ), (173/440:ℚ), (1909/3960:ℚ), (0:ℚ)], ![(247/2000:ℚ), (1557/4000:ℚ), (1909/4000:ℚ), (1/100:ℚ)], ![(2179/15840:ℚ), (5999/15840:ℚ), (1277/2640:ℚ), (0:ℚ)], ![(2179/16000:ℚ), (5999/16000:ℚ), (3831/8000:ℚ), (1/100:ℚ)], ![(247/1980:ℚ), (3101/7920:ℚ), (1277/2640:ℚ), (0:ℚ)], ![(247/2000:ℚ), (3101/8000:ℚ), (3831/8000:ℚ), (1/100:ℚ)]]
      let A : Fin 10 → Fin 3 → ℚ := ![![(1871/3960:ℚ), (2059/5280:ℚ), (2179/15840:ℚ)], ![(1937395441/4194304000:ℚ), (3295396141/8388608000:ℚ), (1218420977/8388608000:ℚ)], ![(1871/3960:ℚ), (173/440:ℚ), (133/990:ℚ)], ![(3876110747/8388608000:ℚ), (3320356039/8388608000:ℚ), (596070607/4194304000:ℚ)], ![(1909/3960:ℚ), (173/440:ℚ), (247/1980:ℚ)], ![(1980851259/4194304000:ℚ), (414196993/1048576000:ℚ), (556664769/4194304000:ℚ)], ![(1277/2640:ℚ), (5999/15840:ℚ), (2179/15840:ℚ)], ![(992209529/2097152000:ℚ), (1600554811/4194304000:ℚ), (609330131/4194304000:ℚ)], ![(1277/2640:ℚ), (3101/7920:ℚ), (247/1980:ℚ)], ![(994005829/2097152000:ℚ), (3299242381/8388608000:ℚ), (1113342303/8388608000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 10,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) ∧
    (let z : Fin 3 → ℝ := ![x, 1, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 6 → Fin 4 → ℚ := ![![(367/3960:ℚ), (1181/2640:ℚ), (3643/7920:ℚ), (0:ℚ)], ![(367/4000:ℚ), (3543/8000:ℚ), (3643/8000:ℚ), (1/100:ℚ)], ![(367/3960:ℚ), (2779/6336:ℚ), (14849/31680:ℚ), (0:ℚ)], ![(367/4000:ℚ), (2779/6400:ℚ), (14849/32000:ℚ), (1/100:ℚ)], ![(2659/31680:ℚ), (1181/2640:ℚ), (14849/31680:ℚ), (0:ℚ)], ![(2659/32000:ℚ), (3543/8000:ℚ), (14849/32000:ℚ), (1/100:ℚ)]]
      let A : Fin 6 → Fin 3 → ℚ := ![![(3643/7920:ℚ), (1181/2640:ℚ), (367/3960:ℚ)], ![(1905764399/4194304000:ℚ), (3727673593/8388608000:ℚ), (849405609/8388608000:ℚ)], ![(14849/31680:ℚ), (2779/6336:ℚ), (367/3960:ℚ)], ![(3878520561/8388608000:ℚ), (732122677/1677721600:ℚ), (424737027/4194304000:ℚ)], ![(14849/31680:ℚ), (1181/2640:ℚ), (2659/31680:ℚ)], ![(1939542223/4194304000:ℚ), (933166517/2097152000:ℚ), (388428743/4194304000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 6,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) := by
  intro x y hx hy
  refine ⟨?_,?_,?_⟩
  · obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox11001010Ray1.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj
  · obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox11001100Ray1.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj
  · obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox1010000Ray1.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj

#print axioms solution

