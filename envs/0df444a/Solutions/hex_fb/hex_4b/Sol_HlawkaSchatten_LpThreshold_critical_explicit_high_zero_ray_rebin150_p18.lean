-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p18
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:30:55.350003+00:00
-- url     : https://prove2.me/submissions/ae408807-a041-4811-b309-e08b9659d06c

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

namespace HlawkaExplicitHighZeroBox100100Ray1

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(247/1980:ℚ), (1063/2640:ℚ), (3743/7920:ℚ), (0:ℚ)],![(3743/7920:ℚ), (1063/2640:ℚ), (247/1980:ℚ)]⟩,
  ⟨![(247/2000:ℚ), (3189/8000:ℚ), (3743/8000:ℚ), (1/100:ℚ)],![(3889314563/8388608000:ℚ), (423253603/1048576000:ℚ), (1113264613/8388608000:ℚ)]⟩,
  ⟨![(247/1980:ℚ), (689/1760:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (689/1760:ℚ), (247/1980:ℚ)]⟩,
  ⟨![(247/2000:ℚ), (6201/16000:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(3963626419/8388608000:ℚ), (3311335473/8388608000:ℚ), (278411527/2097152000:ℚ)]⟩,
  ⟨![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)]⟩,
  ⟨![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(497218793/1048576000:ℚ), (211823579/524288000:ℚ), (127710049/1048576000:ℚ)]⟩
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

private def pw1 := cornerPower qLo qHi (15847165/16777216:ℚ) (9135727726004,9135727726012) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (17707267/16777216:ℚ) (10892768419664,10892768419673) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw2,pw1]⟩

private def pw3 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw4 := cornerPower qLo qHi (12212435/16777216:ℚ) (6045131146580,6045131146603) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (16406739/16777216:ℚ) (9652273638771,9652273638776) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (17147693/16777216:ℚ) (10352247419385,10352247419390) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.1)

private def pw8 := cornerPower qLo qHi (14856717/16777216:ℚ) (8247430475276,8247430475289) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (16600563/16777216:ℚ) (9833628619872,9833628619876) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (16953869/16777216:ℚ) (10167399281901,10167399281906) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (11223833/16777216:ℚ) (5288095716731,5288095716757) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (15418137/16777216:ℚ) (8746834368845,8746834368856) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (16039143/16777216:ℚ) (9311761315152,9311761315159) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (13320985/16777216:ℚ) (6937656921954,6937656921974) (by decide +kernel)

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

private def shift_0000000 : Fin 3 → ℚ := ![(8189/131072:ℚ), (1832341/8388608:ℚ), (-761405/1048576:ℚ)]

private def mixed_0000000 : ℚ := (923/131072:ℚ)

private def form_0000000 : CornerBilinear := cornerBilinearOf 1 shift_0000000 mixed_0000000

private theorem check_0000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000000) (cross:=mixed_0000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000000) (ps:=profiles) box_0000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw19,pw20,pw21,pw22] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_0000001 : RayRectangle := box_000000.half true true

private def box_00000010 : RayRectangle := box_0000001.half false false

private def box_000000100 : RayRectangle := box_00000010.half true false

private def pw23 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw24 := cornerPower qLo qHi (5208489/8388608:ℚ) (4698371953967,4698371953993) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (8354217/8388608:ℚ) (9935098829826,9935098829829) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (8422999/8388608:ℚ) (10065057002364,10065057002367) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw23,![pw24,pw25,pw26,pw24]⟩

private def pw27 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw28 := cornerPower qLo qHi (23436201/33554432:ℚ) (5661917029290,5661917029314) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (31824809/33554432:ℚ) (9195409743981,9195409743989) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (33186903/33554432:ℚ) (9826952613087,9826952613091) (by decide +kernel)

private def pw31 := cornerPower qLo qHi (25533353/33554432:ℚ) (6485699341309,6485699341331) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw27,pw3,![pw28,pw29,pw30,pw31]⟩

private def pw32 := cornerPower qLo qHi (4962013/8388608:ℚ) (4350887230107,4350887230135) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (8107741/8388608:ℚ) (9474544754083,9474544754089) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (8145187/8388608:ℚ) (9543994202618,9543994202624) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (5486301/8388608:ℚ) (5101720224872,5101720224898) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw27,pw23,![pw32,pw33,pw34,pw35]⟩

private def pw36 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.1)

private def pw37 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.1)

private def gap2Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-15/16:ℚ) pw37.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw37 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw38 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.1)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-5/8:ℚ) pw38.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw38 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw39 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.1)

private def shift_000000100 : Fin 3 → ℚ := ![(76497/1048576:ℚ), (2051669/8388608:ℚ), (-724761/1048576:ℚ)]

private def mixed_000000100 : ℚ := (2765/131072:ℚ)

private def form_000000100 : CornerBilinear := cornerBilinearOf 1 shift_000000100 mixed_000000100

private theorem check_000000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000000100) (cross:=mixed_000000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000000100) (ps:=profiles) box_000000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw20,pw22,pw39] (by decide +kernel) (gx:=gap2Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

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

private def box_00000010110 : RayRectangle := box_0000001011.half true false

private def pw40 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (20340961/33554432:ℚ) (4523382867047,4523382867074) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (32923873/33554432:ℚ) (9703793263755,9703793263760) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (33136415/33554432:ℚ) (9803268017813,9803268017817) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (21389537/33554432:ℚ) (4898498148263,4898498148290) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw40,pw23,![pw41,pw42,pw43,pw44]⟩

private def pw45 := cornerPower qLo qHi (9/16:ℚ) (4017478628693,4017478628721) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.1)

private def pw46 := cornerPower qLo qHi (18560069/33554432:ℚ) (3911962743505,3911962743533) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (33240133/33554432:ℚ) (9851946352565,9851946352569) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (32820155/33554432:ℚ) (9655386814055,9655386814060) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (19608645/33554432:ℚ) (4268001772761,4268001772788) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw40,pw45,![pw46,pw47,pw48,pw49]⟩

private def pw50 := cornerPower qLo qHi (9034113/16777216:ℚ) (3748932257083,3748932257111) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (16374145/16777216:ℚ) (9621898972196,9621898972201) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (16131711/16777216:ℚ) (9397083593698,9397083593705) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (10082689/16777216:ℚ) (4461653166008,4461653166035) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw27,pw45,![pw50,pw51,pw52,pw53]⟩

private def pw54 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.1)

private def gap4Cap : ℚ := cornerBlendUpper qHi (-31/32:ℚ) (-15/16:ℚ) pw37.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-31/32:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw37 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw55 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.1)

private def gap5Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-9/16:ℚ) pw55.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-9/16:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw55 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw56 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (HlawkaLower.criticalCornerPowers.2.2.1.1)

private def shift_00000010110 : Fin 3 → ℚ := ![(42039/524288:ℚ), (2179769/8388608:ℚ), (-349635/524288:ℚ)]

private def mixed_00000010110 : ℚ := (533/16384:ℚ)

private def form_00000010110 : CornerBilinear := cornerBilinearOf 1 shift_00000010110 mixed_00000010110

private theorem check_00000010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00000010110) (cross:=mixed_00000010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00000010110) (ps:=profiles) box_00000010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt8 pt6 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw38,pw20,pw20,pw56] (by decide +kernel) (gx:=gap4Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_00000010111 : RayRectangle := box_0000001011.half true true

private theorem check_00000010111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010111 :=
  adaptiveCornerCheck_omitted (r:=box_00000010111) (main:=1) ![⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3669518874201,3669518874229),
    (7142184228789,7142184228836),
    (6666666666663,6666666666715)⟩,⟨(4195786660534,4195786660562),
    (7596218781107,7596218781148),
    (6907329645557,6907329645606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0000001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001011 :=
  adaptiveCornerCheck_split box_0000001011 true check_00000010110 check_00000010111

private theorem check_000000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000101 :=
  adaptiveCornerCheck_split box_000000101 false check_0000001010 check_0000001011

private theorem check_00000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010 :=
  adaptiveCornerCheck_split box_00000010 true check_000000100 check_000000101

private def box_00000011 : RayRectangle := box_0000001.half false true

private def pw57 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (HlawkaLower.criticalCornerPowers.1.1)

private def pw58 := cornerPower qLo qHi (16299421/33554432:ℚ) (3184132135563,3184132135591) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (33076637/33554432:ℚ) (9775252641468,9775252641473) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (31935075/33554432:ℚ) (9245957928905,9245957928912) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (18396573/33554432:ℚ) (3857484953200,3857484953228) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw27,pw57,![pw58,pw59,pw60,pw61]⟩

private def pw62 := cornerPower qLo qHi (7659571/16777216:ℚ) (2885996374902,2885996374930) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (16048179/16777216:ℚ) (9320077371806,9320077371814) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (15409101/16777216:ℚ) (8738710932901,8738710932912) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (9756723/16777216:ℚ) (4235206530683,4235206530711) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw7,pw57,![pw62,pw63,pw64,pw65]⟩

private def gap6Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-7/8:ℚ) pw16.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw66 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.1)

private def gap7Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw66.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw66 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw67 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.1)

private def pw68 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def shift_00000011 : Fin 3 → ℚ := ![(84809/1048576:ℚ), (1086643/4194304:ℚ), (-704659/1048576:ℚ)]

private def mixed_00000011 : ℚ := (129/4096:ℚ)

private def form_00000011 : CornerBilinear := cornerBilinearOf 1 shift_00000011 mixed_00000011

private theorem check_00000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00000011) (cross:=mixed_00000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00000011) (ps:=profiles) box_00000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt10 pt3 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw67,pw20,pw20,pw68] (by decide +kernel) (gx:=gap6Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private theorem check_0000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001 :=
  adaptiveCornerCheck_split box_0000001 false check_00000010 check_00000011

private theorem check_000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000 :=
  adaptiveCornerCheck_split box_000000 true check_0000000 check_0000001

private def box_000001 : RayRectangle := box_00000.half false true

private def pw69 := cornerPower qLo qHi (13866269/16777216:ℚ) (7393125317821,7393125317839) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (15493859/16777216:ℚ) (8815018457322,8815018457333) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (18060573/16777216:ℚ) (11239247409612,11239247409624) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw69,pw69,pw70,pw71]⟩

private def pw72 := cornerPower qLo qHi (13361579/33554432:ℚ) (2323731818519,2323731818545) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (30138795/33554432:ℚ) (8435342037326,8435342037338) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (28581461/33554432:ℚ) (7755018668998,7755018669015) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (21750187/33554432:ℚ) (5030050321592,5030050321618) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw3,pw57,![pw72,pw73,pw74,pw75]⟩

private def gap8Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw18.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw76 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (HlawkaLower.criticalCornerPowers.1.2.2.2.1)

private def gap9Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw66.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw66 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw77 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw78 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_000001 : Fin 3 → ℚ := ![(81461/1048576:ℚ), (520307/2097152:ℚ), (-5842353/8388608:ℚ)]

private def mixed_000001 : ℚ := (23333/1048576:ℚ)

private def form_000001 : CornerBilinear := cornerBilinearOf 1 shift_000001 mixed_000001

private theorem check_000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000001) (cross:=mixed_000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000001) (ps:=profiles) box_000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt11 pt12 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw77,pw19,pw20,pw78] (by decide +kernel) (gx:=gap8Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_00000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000 :=
  adaptiveCornerCheck_split box_00000 false check_000000 check_000001

private def box_00001 : RayRectangle := box_0000.half false true

private def pw79 := cornerPower qLo qHi (23202319/33554432:ℚ) (5572623326202,5572623326227) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (27129329/33554432:ℚ) (7139877841243,7139877841262) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (39979535/33554432:ℚ) (13200682456173,13200682456201) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw57,pw0,![pw79,pw79,pw80,pw81]⟩

private def pw82 := cornerPower qLo qHi (9463775/33554432:ℚ) (1345145053207,1345145053228) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (26240991/33554432:ℚ) (6772891116504,6772891116525) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (24090657/33554432:ℚ) (5914552881224,5914552881248) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw57,pw57,![pw82,pw83,pw84,pw83]⟩

private def pw85 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw86 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.1)

private def shift_00001 : Fin 3 → ℚ := ![(928915/4194304:ℚ), (5971669/16777216:ℚ), (-2042553/4194304:ℚ)]

private def mixed_00001 : ℚ := (632415/2097152:ℚ)

private def form_00001 : CornerBilinear := cornerBilinearOf 1 shift_00001 mixed_00001

private theorem check_00001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00001) (cross:=mixed_00001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00001) (ps:=profiles) box_00001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt13 pt14 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw85,pw77,pw37,pw86] (by decide +kernel) (gx:=gap7Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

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

private def box_00010000100 : RayRectangle := box_0001000010.half true false

private theorem check_00010000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000100 :=
  adaptiveCornerCheck_omitted (r:=box_00010000100) (main:=1) ![⟨(8790356821163,8790356821174),
    (9629511313651,9629511313660),
    (9440428223900,9440428223913)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3009222285514,3009222285541),
    (6666666666663,6666666666715),
    (6165745954114,6165745954171)⟩,⟨(3842044763828,3842044763856),
    (7371682281898,7371682281942),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010000101 : RayRectangle := box_0001000010.half true true

private theorem check_00010000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000101 :=
  adaptiveCornerCheck_omitted (r:=box_00010000101) (main:=1) ![⟨(8790356821163,8790356821174),
    (9629511313651,9629511313660),
    (9440428223900,9440428223913)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2398568731244,2398568731270),
    (6165745954114,6165745954171),
    (5634096291049,5634096291111)⟩,⟨(3169748692871,3169748692899),
    (6907329645557,6907329645606),
    (6165745954114,6165745954171)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000010 :=
  adaptiveCornerCheck_split box_0001000010 true check_00010000100 check_00010000101

private def box_0001000011 : RayRectangle := box_000100001.half false true

private def pw87 := cornerPower qLo qHi (29/32:ℚ) (8555388077909,8555388077921) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (7904585/16777216:ℚ) (3033678497753,3033678497780) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (16293193/16777216:ℚ) (9546611994755,9546611994761) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (15688375/16777216:ℚ) (8991064787722,8991064787731) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (9477449/16777216:ℚ) (4044680523136,4044680523163) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw87,pw57,![pw88,pw89,pw90,pw91]⟩

private def pw92 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.1)

private def pw93 := cornerPower qLo qHi (3078797/8388608:ℚ) (2041981501945,2041981501970) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (8321677/8388608:ℚ) (9873834502256,9873834502260) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (7669107/8388608:ℚ) (8675079669572,8675079669583) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (3865229/8388608:ℚ) (2928443609193,2928443609220) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw87,pw92,![pw93,pw94,pw95,pw96]⟩

private def pw97 := cornerPower qLo qHi (11829719/33554432:ℚ) (1915878086015,1915878086039) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (32801239/33554432:ℚ) (9646568123083,9646568123088) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (30113321/33554432:ℚ) (8424044453822,8424044453834) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (16024023/33554432:ℚ) (3099284043391,3099284043418) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw7,pw92,![pw97,pw98,pw99,pw100]⟩

private def gap10Cap : ℚ := cornerBlendUpper qHi (-29/32:ℚ) (-7/8:ℚ) pw16.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-29/32:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw101 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap11Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-3/8:ℚ) pw101.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw101 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw102 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0001000011 : Fin 3 → ℚ := ![(3281/32768:ℚ), (2464245/8388608:ℚ), (-1264619/2097152:ℚ)]

private def mixed_0001000011 : ℚ := (4559/65536:ℚ)

private def form_0001000011 : CornerBilinear := cornerBilinearOf 1 shift_0001000011 mixed_0001000011

private theorem check_0001000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001000011) (cross:=mixed_0001000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001000011) (ps:=profiles) box_0001000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt17 pt11 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw66,pw20,pw37,pw102] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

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

private def pw103 := cornerPower qLo qHi (9893347/33554432:ℚ) (1443196111228,1443196111250) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (30864867/33554432:ℚ) (8759692725681,8759692725692) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (27855389/33554432:ℚ) (7445100751694,7445100751712) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (18281955/33554432:ℚ) (3819461958475,3819461958503) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw3,pw92,![pw103,pw104,pw105,pw106]⟩

private def pw107 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.1)

private def shift_00010010 : Fin 3 → ℚ := ![(224353/2097152:ℚ), (5029073/16777216:ℚ), (-621967/1048576:ℚ)]

private def mixed_00010010 : ℚ := (21191/262144:ℚ)

private def form_00010010 : CornerBilinear := cornerBilinearOf 1 shift_00010010 mixed_00010010

private theorem check_00010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010010) (cross:=mixed_00010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010010) (ps:=profiles) box_00010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt18 pt13 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw107,pw20,pw37,pw56] (by decide +kernel) (gx:=gap8Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_00010011 : RayRectangle := box_0001001.half true true

private def box_000100110 : RayRectangle := box_00010011.half false false

private def box_0001001100 : RayRectangle := box_000100110.half true false

private def pw108 := cornerPower qLo qHi (5/16:ℚ) (1582545579396,1582545579418) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw109 := cornerPower qLo qHi (10111017/33554432:ℚ) (1493845831589,1493845831611) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (33179689/33554432:ℚ) (9823567137768,9823567137772) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (29734871/33554432:ℚ) (8256863271212,8256863271225) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (14305321/33554432:ℚ) (2589190553497,2589190553524) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw7,pw108,![pw109,pw110,pw111,pw112]⟩

private def pw113 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw114 := cornerPower qLo qHi (2715085/8388608:ℚ) (1673079648353,1673079648376) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (7957965/8388608:ℚ) (9198639004830,9198639004838) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (7246387/8388608:ℚ) (7929512858869,7929512858884) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (4287949/8388608:ℚ) (3452057895501,3452057895528) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw113,pw92,![pw114,pw115,pw116,pw117]⟩

private def pw118 := cornerPower qLo qHi (9149127/33554432:ℚ) (1274953484564,1274953484584) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (32217799/33554432:ℚ) (9376030990748,9376030990755) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (28599609/33554432:ℚ) (7762824638039,7762824638055) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (15440583/33554432:ℚ) (2922341851130,2922341851157) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw113,pw108,![pw118,pw119,pw120,pw121]⟩

private def gap12Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-13/16:ℚ) pw68.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw68 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw122 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (HlawkaLower.criticalCornerPowers.2.1.2.2.1)

private def gap13Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-5/16:ℚ) pw122.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-5/16:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw122 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw123 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0001001100 : Fin 3 → ℚ := ![(124131/1048576:ℚ), (5352493/16777216:ℚ), (-17665/32768:ℚ)]

private def mixed_0001001100 : ℚ := (7489/65536:ℚ)

private def form_0001001100 : CornerBilinear := cornerBilinearOf 1 shift_0001001100 mixed_0001001100

private theorem check_0001001100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001001100) (cross:=mixed_0001001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001001100) (ps:=profiles) box_0001001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt20 pt21 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw20,pw77,pw123] (by decide +kernel) (gx:=gap12Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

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

private def pw124 := cornerPower qLo qHi (7462589/33554432:ℚ) (923083097191,923083097209) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (32628413/33554432:ℚ) (9566133990712,9566133990718) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (28188995/33554432:ℚ) (7586918409644,7586918409661) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (13754045/33554432:ℚ) (2432838023337,2432838023363) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw113,pw76,![pw124,pw125,pw126,pw127]⟩

private def pw128 := cornerPower qLo qHi (6516177/33554432:ℚ) (744546480899,744546480915) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (31682001/33554432:ℚ) (9130095773296,9130095773305) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (27038255/33554432:ℚ) (7101925523461,7101925523480) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (14904785/33554432:ℚ) (2763254569969,2763254569996) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw3,pw76,![pw128,pw129,pw130,pw131]⟩

private def gap14Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-3/4:ℚ) pw18.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw132 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap15Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-1/4:ℚ) pw132.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw132 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw133 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_000100111 : Fin 3 → ℚ := ![(71663/524288:ℚ), (5676053/16777216:ℚ), (-516523/1048576:ℚ)]

private def mixed_000100111 : ℚ := (20581/131072:ℚ)

private def form_000100111 : CornerBilinear := cornerBilinearOf 1 shift_000100111 mixed_000100111

private theorem check_000100111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100111) (cross:=mixed_000100111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100111) (ps:=profiles) box_000100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt23 pt19 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw133,pw20,pw16,pw55] (by decide +kernel) (gx:=gap14Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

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

private def box_000101010 : RayRectangle := box_00010101.half false false

private theorem check_000101010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101010 :=
  adaptiveCornerCheck_omitted (r:=box_000101010) (main:=1) ![⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩,⟨(1840611287094,1840611287117),
    (6165745954114,6165745954171),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000101011 : RayRectangle := box_00010101.half false true

private def box_0001010110 : RayRectangle := box_000101011.half true false

private def pw134 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw135 := cornerPower qLo qHi (5807461/33554432:ℚ) (620344985548,620344985563) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (33070437/33554432:ℚ) (9772348662186,9772348662191) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (27746971/33554432:ℚ) (7399224620021,7399224620039) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (12098917/33554432:ℚ) (1985437555653,1985437555678) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw113,pw134,![pw135,pw136,pw137,pw138]⟩

private def pw139 := cornerPower qLo qHi (4878231/33554432:ℚ) (470558551510,470558551523) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (32141207/33554432:ℚ) (9340727033431,9340727033438) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (26579049/33554432:ℚ) (6911705515654,6911705515674) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (13266839/33554432:ℚ) (2297671596206,2297671596232) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw3,pw134,![pw139,pw140,pw141,pw142]⟩

private def pw143 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (HlawkaLower.criticalCornerPowers.2.1.1)

private def gap16Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-3/16:ℚ) pw143.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-3/16:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw143 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0001010110 : Fin 3 → ℚ := ![(42723/262144:ℚ), (6209401/16777216:ℚ), (-191593/524288:ℚ)]

private def mixed_0001010110 : ℚ := (8591/32768:ℚ)

private def form_0001010110 : CornerBilinear := cornerBilinearOf 1 shift_0001010110 mixed_0001010110

private theorem check_0001010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001010110) (cross:=mixed_0001010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001010110) (ps:=profiles) box_0001010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt25 pt24 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw132,pw20,pw85,pw107] (by decide +kernel) (gx:=gap14Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_0001010111 : RayRectangle := box_000101011.half true true

private theorem check_0001010111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010111 :=
  adaptiveCornerCheck_omitted (r:=box_0001010111) (main:=1) ![⟨(6762016379352,6762016379372),
    (8856253776909,8856253776931),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(527515193131,527515193144),
    (3756064194031,3756064194101),
    (2962962962958,2962962963027)⟩,⟨(2112786109142,2112786109167),
    (6165745954114,6165745954171),
    (5064145854069,5064145854135)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000101011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101011 :=
  adaptiveCornerCheck_split box_000101011 true check_0001010110 check_0001010111

private theorem check_00010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010101 :=
  adaptiveCornerCheck_split box_00010101 false check_000101010 check_000101011

private theorem check_0001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010 :=
  adaptiveCornerCheck_split box_0001010 false check_00010100 check_00010101

private def box_0001011 : RayRectangle := box_000101.half true true

private def box_00010110 : RayRectangle := box_0001011.half false false

private def box_000101100 : RayRectangle := box_00010110.half true false

private theorem check_000101100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101100 :=
  adaptiveCornerCheck_omitted (r:=box_000101100) (main:=1) ![⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (2962962962958,2962962963027),
    (1975308641971,1975308642033)⟩,⟨(527515193131,527515193144),
    (4444444444440,4444444444509),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000101101 : RayRectangle := box_00010110.half true true

private theorem check_000101101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101101 :=
  adaptiveCornerCheck_omitted (r:=box_000101101) (main:=1) ![⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(41152263373,41152263377),
    (1975308641971,1975308642033),
    (0,0)⟩,⟨(234754012125,234754012134),
    (3756064194031,3756064194101),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010110 :=
  adaptiveCornerCheck_split box_00010110 true check_000101100 check_000101101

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

private def pw144 := cornerPower qLo qHi (2821487/33554432:ℚ) (197576122811,197576122820) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (27987311/33554432:ℚ) (7501063410063,7501063410080) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (22344337/33554432:ℚ) (5249567060198,5249567060224) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (19598703/33554432:ℚ) (4264572473824,4264572473852) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw57,pw76,![pw144,pw145,pw146,pw147]⟩

private def gap17Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw132.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw132 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw148 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def shift_000110 : Fin 3 → ℚ := ![(87841/524288:ℚ), (5973263/16777216:ℚ), (-510439/1048576:ℚ)]

private def mixed_000110 : ℚ := (101557/524288:ℚ)

private def form_000110 : CornerBilinear := cornerBilinearOf 1 shift_000110 mixed_000110

private theorem check_000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000110) (cross:=mixed_000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000110) (ps:=profiles) box_000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt24 pt15 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw148,pw19,pw16,pw68] (by decide +kernel) (gx:=gap7Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_000111 : RayRectangle := box_00011.half true true

private def box_0001110 : RayRectangle := box_000111.half true false

private def pw149 := cornerPower qLo qHi (3291735/33554432:ℚ) (252256662021,252256662031) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (32651863/33554432:ℚ) (9577033165566,9577033165572) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (26068393/33554432:ℚ) (6702419933785,6702419933806) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (11680343/33554432:ℚ) (1877676312798,1877676312822) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw3,pw17,![pw149,pw150,pw151,pw152]⟩

private def pw153 := cornerPower qLo qHi (44361/16777216:ℚ) (821131535,821131538) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (14724425/16777216:ℚ) (8131335230927,8131335230941) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (10441399/16777216:ℚ) (4715841662972,4715841662998) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (8432969/16777216:ℚ) (3361315406244,3361315406272) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw57,pw17,![pw153,pw154,pw155,pw156]⟩

private def pw157 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap18Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw157.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw157 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw158 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0001110 : Fin 3 → ℚ := ![(185371/524288:ℚ), (8710501/16777216:ℚ), (347741/2097152:ℚ)]

private def mixed_0001110 : ℚ := (491677/524288:ℚ)

private def form_0001110 : CornerBilinear := cornerBilinearOf 1 shift_0001110 mixed_0001110

private theorem check_0001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001110) (cross:=mixed_0001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001110) (ps:=profiles) box_0001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt28 pt27 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw158,pw20,pw68,pw102] (by decide +kernel) (gx:=gap7Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_0001111 : RayRectangle := box_000111.half true true

private def box_00011110 : RayRectangle := box_0001111.half false false

private def box_000111100 : RayRectangle := box_00011110.half true false

private def pw159 := cornerPower qLo qHi (1786563/33554432:ℚ) (95759803780,95759803786) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (33243843/33554432:ℚ) (9853689228059,9853689228063) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (25476413/33554432:ℚ) (6462790560721,6462790560743) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (10175171/33554432:ℚ) (1508896582722,1508896582744) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw159,pw160,pw161,pw162]⟩

private def pw163 := cornerPower qLo qHi (389025/8388608:ℚ) (76933568423,76933568428) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (7729057/8388608:ℚ) (8782807422346,8782807422357) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (5902431/8388608:ℚ) (5728504241966,5728504241990) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (3534753/8388608:ℚ) (2541643948437,2541643948463) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw23,pw17,![pw163,pw164,pw165,pw166]⟩

private def pw167 := cornerPower qLo qHi (128943/16777216:ℚ) (4455318091,4455318095) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (15857583/16777216:ℚ) (9145248634745,9145248634754) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (11405393/16777216:ℚ) (5424316270543,5424316270568) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (6420399/16777216:ℚ) (2181827479517,2181827479542) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw23,pw15,![pw167,pw168,pw169,pw170]⟩

private def pw171 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.1)

private def gap19Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw171.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw171 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw172 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.1)

private def shift_000111100 : Fin 3 → ℚ := ![(775433/2097152:ℚ), (9128293/16777216:ℚ), (3067/4096:ℚ)]

private def mixed_000111100 : ℚ := (103479/65536:ℚ)

private def form_000111100 : CornerBilinear := cornerBilinearOf 1 shift_000111100 mixed_000111100

private theorem check_000111100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000111100) (cross:=mixed_000111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000111100) (ps:=profiles) box_000111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt30 pt31 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw157,pw20,pw39,pw172] (by decide +kernel) (gx:=gap3Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_000111101 : RayRectangle := box_00011110.half true true

private theorem check_000111101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111101 :=
  adaptiveCornerCheck_omitted (r:=box_000111101) (main:=1) ![⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(41152263373,41152263377),
    (1975308641971,1975308642033),
    (0,0)⟩,⟨(1840611287094,1840611287117),
    (6165745954114,6165745954171),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011110 :=
  adaptiveCornerCheck_split box_00011110 true check_000111100 check_000111101

private def box_00011111 : RayRectangle := box_0001111.half false true

private def pw173 := cornerPower qLo qHi (0:ℚ) (0,0) (HlawkaLower.criticalCornerPowers.1.2.2.1)

private def pw174 := cornerPower qLo qHi (667693/33554432:ℚ) (20123544539,20123544543) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (32886739/33554432:ℚ) (9686452108349,9686452108354) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (21639213/33554432:ℚ) (4989434005946,4989434005972) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (11915219/33554432:ℚ) (1937871605439,1937871605463) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw23,pw173,![pw174,pw175,pw176,pw177]⟩

private def pw178 := cornerPower qLo qHi (297045/4194304:ℚ) (150504827398,150504827405) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (3897259/4194304:ℚ) (8900997688388,8900997688398) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (2394197/4194304:ℚ) (4112080383248,4112080383276) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (1800107/4194304:ℚ) (2616650177971,2616650177998) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw57,pw173,![pw178,pw179,pw180,pw181]⟩

private def gap20Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-1/2:ℚ) pw66.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw66 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap21Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap21 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw182 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (HlawkaLower.criticalCornerPowers.2.1.2.1)

private def shift_00011111 : Fin 3 → ℚ := ![(388485/2097152:ℚ), (1891547/4194304:ℚ), (-666543/1048576:ℚ)]

private def mixed_00011111 : ℚ := (-241289/262144:ℚ)

private def form_00011111 : CornerBilinear := cornerBilinearOf 1 shift_00011111 mixed_00011111

private theorem check_00011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011111) (cross:=mixed_00011111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011111) (ps:=profiles) box_00011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt33 pt29 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw182,pw20,pw67,pw123] (by decide +kernel) (gx:=gap20Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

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

private def pw183 := cornerPower qLo qHi (1352413/16777216:ℚ) (184785663334,184785663342) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (18129629/16777216:ℚ) (11307435930708,11307435930720) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (15424803/16777216:ℚ) (8752828941312,8752828941323) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw0,pw173,![pw183,pw184,pw185,pw183]⟩

private def pw186 := cornerPower qLo qHi (100617/33554432:ℚ) (1002340197,1002340200) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (37849353/33554432:ℚ) (12103392561704,12103392561723) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (29259511/33554432:ℚ) (8048629726574,8048629726589) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw0,pw17,![pw186,pw187,pw188,pw186]⟩

private def pw189 := cornerPower qLo qHi (1108893/33554432:ℚ) (44966805466,44966805470) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (34663325/33554432:ℚ) (10528831842273,10528831842279) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (28251235/33554432:ℚ) (7613486153861,7613486153878) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (5303197/33554432:ℚ) (537166371902,537166371916) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw7,pw173,![pw189,pw190,pw191,pw192]⟩

private def pw193 := cornerPower qLo qHi (501211/16777216:ℚ) (38318524813,38318524817) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (18373157/16777216:ℚ) (11549117134009,11549117134024) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (13084123/16777216:ℚ) (6743156414441,6743156414462) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (1595941/16777216:ℚ) (240236480491,240236480500) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw7,pw17,![pw193,pw194,pw195,pw196]⟩

private def gap22Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap22 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw197 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_00100000 : Fin 3 → ℚ := ![(501219/2097152:ℚ), (3357289/8388608:ℚ), (3436095/2097152:ℚ)]

private def mixed_00100000 : ℚ := (246447/131072:ℚ)

private def form_00100000 : CornerBilinear := cornerBilinearOf 1 shift_00100000 mixed_00100000

private theorem check_00100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100000) (cross:=mixed_00100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100000) (ps:=profiles) box_00100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt36 pt37 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw182,pw197,pw37,pw143] (by decide +kernel) (gx:=gap0Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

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

private def pw198 := cornerPower qLo qHi (1094351/16777216:ℚ) (132107263227,132107263234) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (19877169/16777216:ℚ) (13083023879005,13083023879031) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (13677263/16777216:ℚ) (7234041915282,7234041915300) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw0,pw76,![pw198,pw199,pw200,pw198]⟩

private def pw201 := cornerPower qLo qHi (665345/8388608:ℚ) (180103483966,180103483974) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (8771839/8388608:ℚ) (10733700272718,10733700272727) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (5908225/8388608:ℚ) (5737419470025,5737419470049) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (1431807/8388608:ℚ) (606816251147,606816251161) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw3,pw17,![pw201,pw202,pw203,pw204]⟩

private def pw205 := cornerPower qLo qHi (1462283/8388608:ℚ) (627414823776,627414823791) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (9023477/8388608:ℚ) (11225817468365,11225817468377) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (5656587/8388608:ℚ) (5354966548340,5354966548365) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (634869/8388608:ℚ) (167204467645,167204467653) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw3,pw76,![pw205,pw206,pw207,pw208]⟩

private def gap23Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw157.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw157 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw209 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.1)

private def shift_0010001 : Fin 3 → ℚ := ![(582685/1048576:ℚ), (91507/131072:ℚ), (-3785899/2097152:ℚ)]

private def mixed_0010001 : ℚ := (-898433/524288:ℚ)

private def form_0010001 : CornerBilinear := cornerBilinearOf 1 shift_0010001 mixed_0010001

private theorem check_0010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010001) (cross:=mixed_0010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010001) (ps:=profiles) box_0010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt39 pt40 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw143,pw209,pw16,pw143] (by decide +kernel) (gx:=gap1Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private theorem check_001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000 :=
  adaptiveCornerCheck_split box_001000 true check_0010000 check_0010001

private def box_001001 : RayRectangle := box_00100.half true true

private def pw210 := cornerPower qLo qHi (134233/524288:ℚ) (1153880553366,1153880553385) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (652199/524288:ℚ) (14134180366719,14134180366755) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (396377/524288:ℚ) (6419306655475,6419306655497) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw0,pw57,![pw210,pw211,pw212,pw210]⟩

private def pw213 := cornerPower qLo qHi (1585955/4194304:ℚ) (2140725111609,2140725111634) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (4705501/4194304:ℚ) (11999481549295,11999481549313) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (2634531/4194304:ℚ) (4785269215170,4785269215197) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (537379/4194304:ℚ) (385134487279,385134487291) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw3,pw57,![pw213,pw214,pw215,pw216]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw132.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw132 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw217 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw218 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def shift_001001 : Fin 3 → ℚ := ![(242543/1048576:ℚ), (2023549/4194304:ℚ), (-1976549/2097152:ℚ)]

private def mixed_001001 : ℚ := (-218149/524288:ℚ)

private def form_001001 : CornerBilinear := cornerBilinearOf 1 shift_001001 mixed_001001

private theorem check_001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001001) (cross:=mixed_001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001001) (ps:=profiles) box_001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt42 pt41 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw148,pw217,pw85,pw218] (by decide +kernel) (gx:=gap1Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private theorem check_00100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100 :=
  adaptiveCornerCheck_split box_00100 true check_001000 check_001001

private def box_00101 : RayRectangle := box_0010.half false true

private def box_001010 : RayRectangle := box_00101.half true false

private def box_0010100 : RayRectangle := box_001010.half true false

private def box_00101000 : RayRectangle := box_0010100.half false false

private theorem check_00101000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00101000 :=
  adaptiveCornerCheck_omitted (r:=box_00101000) (main:=1) ![⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(123456790122,123456790128),
    (0,0),
    (2962962962958,2962962963027)⟩,⟨(1111111111109,1111111111128),
    (5634096291049,5634096291111),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00101001 : RayRectangle := box_0010100.half false true

private theorem check_00101001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00101001 :=
  adaptiveCornerCheck_omitted (r:=box_00101001) (main:=1) ![⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(123456790122,123456790128),
    (0,0),
    (2962962962958,2962962963027)⟩,⟨(2112786109142,2112786109167),
    (6666666666663,6666666666715),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010100 :=
  adaptiveCornerCheck_split box_0010100 false check_00101000 check_00101001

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

private def pw219 := cornerPower qLo qHi (11325925/16777216:ℚ) (5364535814926,5364535814951) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (22228507/16777216:ℚ) (15619502560726,15619502560776) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw219,pw220,pw219,pw219]⟩

private def pw221 := cornerPower qLo qHi (27218061/33554432:ℚ) (7176925951416,7176925951435) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (39890803/33554432:ℚ) (13154276277255,13154276277282) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (18829453/33554432:ℚ) (4002336425383,4002336425410) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw221,pw222,pw223,pw223]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw66.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw66 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw224 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def pw225 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.1)

private def shift_00110 : Fin 3 → ℚ := ![(567059/4194304:ℚ), (3869131/8388608:ℚ), (-3775131/4194304:ℚ)]

private def mixed_00110 : ℚ := (-469483/2097152:ℚ)

private def form_00110 : CornerBilinear := cornerBilinearOf 1 shift_00110 mixed_00110

private theorem check_00110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110) (cross:=mixed_00110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110) (ps:=profiles) box_00110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt44 pt43 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw68,pw224,pw39,pw225] (by decide +kernel) (gx:=gap1Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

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

private def pw226 := cornerPower qLo qHi (19248571/33554432:ℚ) (4144451715032,4144451715060) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (22694469/33554432:ℚ) (5380542064424,5380542064450) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (44414395/33554432:ℚ) (15595776406377,15595776406426) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw76,pw0,![pw226,pw226,pw227,pw228]⟩

private def pw229 := cornerPower qLo qHi (5609569/33554432:ℚ) (587176682148,587176682162) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (22386785/33554432:ℚ) (5265382213905,5265382213930) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (19556255/33554432:ℚ) (4249942312721,4249942312749) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (30775393/33554432:ℚ) (8719479234678,8719479234689) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw76,pw57,![pw229,pw230,pw231,pw232]⟩

private def shift_01000 : Fin 3 → ℚ := ![(54955/524288:ℚ), (4993119/16777216:ℚ), (-1287713/2097152:ℚ)]

private def mixed_01000 : ℚ := (49771/1048576:ℚ)

private def form_01000 : CornerBilinear := cornerBilinearOf 1 shift_01000 mixed_01000

private theorem check_01000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01000) (cross:=mixed_01000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01000) (ps:=profiles) box_01000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt15 pt46 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw67,pw68,pw68,pw224] (by decide +kernel) (gx:=gap17Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_01001 : RayRectangle := box_0100.half true true

private def pw233 := cornerPower qLo qHi (6357493/33554432:ℚ) (716014224841,716014224857) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (27196939/33554432:ℚ) (7168100504301,7168100504320) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (14746101/33554432:ℚ) (2716771923720,2716771923747) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (18808331/33554432:ℚ) (3995222859085,3995222859113) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw76,pw173,![pw233,pw234,pw235,pw236]⟩

private def gap26Cap : ℚ := 4*(pw76.cert.values.hi)

private theorem gap26 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_uniform pw76 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01001 : Fin 3 → ℚ := ![(213171/4194304:ℚ), (3219295/8388608:ℚ), (-3705381/8388608:ℚ)]

private def mixed_01001 : ℚ := (-126927/2097152:ℚ)

private def form_01001 : CornerBilinear := cornerBilinearOf 1 shift_01001 mixed_01001

private theorem check_01001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01001) (cross:=mixed_01001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01001) (ps:=profiles) box_01001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt34 pt47 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw122,pw37,pw67,pw37] (by decide +kernel) (gx:=gap17Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private theorem check_0100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0100 :=
  adaptiveCornerCheck_split box_0100 true check_01000 check_01001

private def box_0101 : RayRectangle := box_010.half false true

private def pw237 := cornerPower qLo qHi (3826777/8388608:ℚ) (2882403926556,2882403926583) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (4561831/8388608:ℚ) (3808000950066,3808000950094) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (12215385/8388608:ℚ) (18142337226913,18142337226989) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw173,pw0,![pw237,pw237,pw238,pw239]⟩

private def pw240 := cornerPower qLo qHi (5367595/16777216:ℚ) (1642624939143,1642624939166) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (11409621/16777216:ℚ) (5427503664918,5427503664943) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw173,pw173,![pw240,pw241,pw240,pw241]⟩

private def gap27Cap : ℚ := 4*(pw17.cert.values.hi)

private theorem gap27 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_uniform pw17 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap28Cap : ℚ := 4*(pw57.cert.values.hi)

private theorem gap28 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_uniform pw57 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw242 := cornerPower (2-qHi) (2-qLo) (32/47:ℚ) (8525313722457,8525313722495) (by decide +kernel)

private def shift_0101 : Fin 3 → ℚ := ![(-183393/4194304:ℚ), (3021013/8388608:ℚ), (-4632541/8388608:ℚ)]

private def mixed_0101 : ℚ := (-218117/2097152:ℚ)

private def form_0101 : CornerBilinear := cornerBilinearOf 1 shift_0101 mixed_0101

private theorem check_0101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101) (cross:=mixed_0101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101) (ps:=profiles) box_0101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt48 pt49 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw68,pw225,pw242] (by decide +kernel) (gx:=gap27Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private theorem check_010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_split box_010 false check_0100 check_0101

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def box_011000 : RayRectangle := box_01100.half true false

private def box_0110000 : RayRectangle := box_011000.half false false

private def box_01100000 : RayRectangle := box_0110000.half true false

private def pw243 := cornerPower qLo qHi (1399645/8388608:ℚ) (585354601911,585354601925) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (8037539/8388608:ℚ) (9344849407166,9344849407174) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (4545373/8388608:ℚ) (3786249151865,3786249151892) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (2794659/8388608:ℚ) (1751461495058,1751461495082) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw57,pw17,![pw243,pw244,pw245,pw246]⟩

private def pw247 := cornerPower qLo qHi (2151939/16777216:ℚ) (385822802339,385822802350) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (14625277/16777216:ℚ) (8044724937654,8044724937669) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (8443395/16777216:ℚ) (3367904451075,3367904451103) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (8333821/16777216:ℚ) (3298894041840,3298894041868) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw92,pw173,![pw247,pw248,pw249,pw250]⟩

private def pw251 := cornerPower qLo qHi (7680789/33554432:ℚ) (966225916822,966225916840) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (30067947/33554432:ℚ) (8403935171223,8403935171235) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (16069397/33554432:ℚ) (3113205198445,3113205198473) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (13290731/33554432:ℚ) (2304233360568,2304233360594) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw92,pw17,![pw251,pw252,pw253,pw254]⟩

private def shift_01100000 : Fin 3 → ℚ := ![(84817/1048576:ℚ), (209087/524288:ℚ), (-217979/262144:ℚ)]

private def mixed_01100000 : ℚ := (-154691/262144:ℚ)

private def form_01100000 : CornerBilinear := cornerBilinearOf 1 shift_01100000 mixed_01100000

private theorem check_01100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100000) (cross:=mixed_01100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100000) (ps:=profiles) box_01100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt51 pt52 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw132,pw19,pw102,pw66] (by decide +kernel) (gx:=gap11Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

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

private def pw255 := cornerPower qLo qHi (11181823/33554432:ℚ) (1752252991643,1752252991667) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (30761217/33554432:ℚ) (8713114194956,8713114194967) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (15376127/33554432:ℚ) (2903030227757,2903030227784) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (9789697/33554432:ℚ) (1419305039375,1419305039397) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw92,pw76,![pw255,pw256,pw257,pw258]⟩

private def pw259 := cornerPower qLo qHi (13418987/33554432:ℚ) (2339575814278,2339575814304) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (28524053/33554432:ℚ) (7730344953647,7730344953663) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (11746837/33554432:ℚ) (1894646574168,1894646574192) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw76,pw76,![pw259,pw260,pw259,pw261]⟩

private def gap29Cap : ℚ := 4*(pw17.cert.values.hi)

private theorem gap29 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_uniform pw17 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0110001 : Fin 3 → ℚ := ![(43537/2097152:ℚ), (6312493/16777216:ℚ), (-202143/262144:ℚ)]

private def mixed_0110001 : ℚ := (-183549/524288:ℚ)

private def form_0110001 : CornerBilinear := cornerBilinearOf 1 shift_0110001 mixed_0110001

private theorem check_0110001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110001) (cross:=mixed_0110001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110001) (ps:=profiles) box_0110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt52 pt54 pt48 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw148,pw37,pw123,pw55] (by decide +kernel) (gx:=gap15Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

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

private def pw262 := cornerPower qLo qHi (20738387/33554432:ℚ) (4664258299420,4664258299447) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (29593261/33554432:ℚ) (8194625190713,8194625190727) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (12349779/33554432:ℚ) (2051079573847,2051079573872) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (4427437/33554432:ℚ) (403525462961,403525462972) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw76,pw57,![pw262,pw263,pw264,pw265]⟩

private def pw266 := cornerPower qLo qHi (12791019/16777216:ℚ) (6505310587641,6505310587663) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (12374805/16777216:ℚ) (6173013529088,6173013529111) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (4402411/16777216:ℚ) (1199748816690,1199748816710) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (3986197/16777216:ℚ) (1025009762833,1025009762851) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw173,pw57,![pw266,pw267,pw268,pw269]⟩

private def gap30Cap : ℚ := 4*(pw76.cert.values.hi)

private theorem gap30 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_uniform pw76 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01110 : Fin 3 → ℚ := ![(-183393/4194304:ℚ), (3021013/8388608:ℚ), (-50455/65536:ℚ)]

private def mixed_01110 : ℚ := (-232977/1048576:ℚ)

private def form_01110 : CornerBilinear := cornerBilinearOf 1 shift_01110 mixed_01110

private theorem check_01110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01110) (cross:=mixed_01110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01110) (ps:=profiles) box_01110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt56 pt50 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw39,pw77,pw107,pw225] (by decide +kernel) (gx:=gap27Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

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

private def pw270 := cornerPower qLo qHi (20445875/16777216:ℚ) (13681250061889,13681250061921) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (13108557/16777216:ℚ) (6763126009586,6763126009607) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (3668659/16777216:ℚ) (898644387230,898644387247) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw173,pw0,![pw270,pw271,pw272,pw272]⟩

private def pw273 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw274 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pt59 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw273,pw273,pw273,pw274]⟩

private def pw275 := cornerPower qLo qHi (64790967/33554432:ℚ) (28374363479451,28374363479653) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (2317897/33554432:ℚ) (144678549821,144678549828) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw275,pw276,pw276,pw276]⟩

private def gap31Cap : ℚ := 4*(pw57.cert.values.hi)

private theorem gap31 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_uniform pw57 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap32Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap32 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw277 := cornerPower (2-qHi) (2-qLo) (16/31:ℚ) (7599480737076,7599480737133) (by decide +kernel)

private def pw278 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_1 : Fin 3 → ℚ := ![(-2838949/16777216:ℚ), (3984895/16777216:ℚ), (-11322213/16777216:ℚ)]

private def mixed_1 : ℚ := (-1070763/4194304:ℚ)

private def form_1 : CornerBilinear := cornerBilinearOf 1 shift_1 mixed_1

private theorem check_1 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1) (cross:=mixed_1)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1) (ps:=profiles) box_1 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt49 pt58 pt59 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw277,pw68,pw55,pw278] (by decide +kernel) (gx:=gap31Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private theorem check_root : AdaptiveCornerCheck 1 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 6 → Fin 4 → ℚ := ![![(247/1980:ℚ), (1063/2640:ℚ), (3743/7920:ℚ), (0:ℚ)], ![(247/2000:ℚ), (3189/8000:ℚ), (3743/8000:ℚ), (1/100:ℚ)], ![(247/1980:ℚ), (689/1760:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(247/2000:ℚ), (6201/16000:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(3743/7920:ℚ), (1063/2640:ℚ), (247/1980:ℚ)], ![(3889314563/8388608000:ℚ), (423253603/1048576000:ℚ), (1113264613/8388608000:ℚ)], ![(7663/15840:ℚ), (689/1760:ℚ), (247/1980:ℚ)], ![(3963626419/8388608000:ℚ), (3311335473/8388608000:ℚ), (278411527/2097152000:ℚ)], ![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)], ![(497218793/1048576000:ℚ), (211823579/524288000:ℚ), (127710049/1048576000:ℚ)]]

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


end HlawkaExplicitHighZeroBox100100Ray1
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaExplicitHighZeroBox10101010Ray1

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(367/3960:ℚ), (3593/7920:ℚ), (3593/7920:ℚ), (0:ℚ)],![(3593/7920:ℚ), (3593/7920:ℚ), (367/3960:ℚ)]⟩,
  ⟨![(367/4000:ℚ), (3593/8000:ℚ), (3593/8000:ℚ), (1/100:ℚ)],![(3760388803/8388608000:ℚ), (3776740193/8388608000:ℚ), (212869751/2097152000:ℚ)]⟩,
  ⟨![(367/3960:ℚ), (1181/2640:ℚ), (3643/7920:ℚ), (0:ℚ)],![(3643/7920:ℚ), (1181/2640:ℚ), (367/3960:ℚ)]⟩,
  ⟨![(367/4000:ℚ), (3543/8000:ℚ), (3643/8000:ℚ), (1/100:ℚ)],![(3810649263/8388608000:ℚ), (1863238109/4194304000:ℚ), (851482519/8388608000:ℚ)]⟩,
  ⟨![(607/7920:ℚ), (7313/15840:ℚ), (7313/15840:ℚ), (0:ℚ)],![(7313/15840:ℚ), (7313/15840:ℚ), (607/7920:ℚ)]⟩,
  ⟨![(607/8000:ℚ), (7313/16000:ℚ), (7313/16000:ℚ), (1/100:ℚ)],![(3825510609/8388608000:ℚ), (3844615349/8388608000:ℚ), (359241021/4194304000:ℚ)]⟩,
  ⟨![(59/660:ℚ), (1181/2640:ℚ), (1223/2640:ℚ), (0:ℚ)],![(1223/2640:ℚ), (1181/2640:ℚ), (59/660:ℚ)]⟩,
  ⟨![(177/2000:ℚ), (3543/8000:ℚ), (3669/8000:ℚ), (1/100:ℚ)],![(3837909879/8388608000:ℚ), (3726473823/8388608000:ℚ), (412112149/4194304000:ℚ)]⟩,
  ⟨![(607/7920:ℚ), (911/1980:ℚ), (1223/2640:ℚ), (0:ℚ)],![(1223/2640:ℚ), (911/1980:ℚ), (607/7920:ℚ)]⟩,
  ⟨![(607/8000:ℚ), (911/2000:ℚ), (3669/8000:ℚ), (1/100:ℚ)],![(3838635829/8388608000:ℚ), (3831488159/8388608000:ℚ), (179621003/2097152000:ℚ)]⟩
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

private def pw1 := cornerPower qLo qHi (29353759/33554432:ℚ) (8089759356246,8089759356260) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (37755105/33554432:ℚ) (12055659062562,12055659062580) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw2,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (HlawkaLower.criticalCornerPowers.1.1)

private def pw4 := cornerPower qLo qHi (7176675/16777216:ℚ) (2602982164689,2602982164716) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (15565283/16777216:ℚ) (8879511308016,8879511308026) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (17989149/16777216:ℚ) (11168880907398,11168880907409) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (21465579/33554432:ℚ) (4926128423444,4926128423471) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (28866069/33554432:ℚ) (7877769888512,7877769888527) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (38242795/33554432:ℚ) (12303408626197,12303408626217) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw7,pw8,pw9]⟩

private def pw10 := cornerPower qLo qHi (6729537/33554432:ℚ) (783554314219,783554314236) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (23506753/33554432:ℚ) (5688955782936,5688955782960) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (26824895/33554432:ℚ) (7013306931336,7013306931355) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw12,pw11]⟩

private def pw13 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (HlawkaLower.criticalCornerPowers.1.2.2.2.1)

private def pw14 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.1)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw16 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.1)

private def pw17 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0000 : Fin 3 → ℚ := ![(514581/4194304:ℚ), (1411265/16777216:ℚ), (-6083067/8388608:ℚ)]

private def mixed_0000 : ℚ := (264367/4194304:ℚ)

private def form_0000 : CornerBilinear := cornerBilinearOf 1 shift_0000 mixed_0000

private theorem check_0000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000) (cross:=mixed_0000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000) (ps:=profiles) box_0000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw16,pw17,pw17] (by decide +kernel) (gx:=gap0Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_0001 : RayRectangle := box_000.half true true

private def box_00010 : RayRectangle := box_0001.half false false

private def box_000100 : RayRectangle := box_00010.half true false

private def pw18 := cornerPower qLo qHi (3558703/16777216:ℚ) (856330934473,856330934490) (by decide +kernel)

private def pw19 := cornerPower qLo qHi (16141615/16777216:ℚ) (9406229363206,9406229363213) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (17412817/16777216:ℚ) (10607078455829,10607078455837) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw18,pw19,pw20,pw18]⟩

private def pw21 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw22 := cornerPower qLo qHi (5177073/16777216:ℚ) (1551178266531,1551178266553) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (13565681/16777216:ℚ) (7140725883743,7140725883763) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (15794447/16777216:ℚ) (9087605409702,9087605409711) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (9371377/16777216:ℚ) (3973167305165,3973167305193) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw21,pw3,![pw22,pw23,pw24,pw25]⟩

private def pw26 := cornerPower qLo qHi (3359103/33554432:ℚ) (260488087276,260488087286) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (28524927/33554432:ℚ) (7730720377580,7730720377596) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (30195329/33554432:ℚ) (8460434521555,8460434521567) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (11747711/33554432:ℚ) (1894870007078,1894870007102) (by decide +kernel)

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

private def pw34 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.1)

private def pw35 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw36 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.1)

private def shift_000100 : Fin 3 → ℚ := ![(338451/2097152:ℚ), (1294535/8388608:ℚ), (-519509/1048576:ℚ)]

private def mixed_000100 : ℚ := (240901/1048576:ℚ)

private def form_000100 : CornerBilinear := cornerBilinearOf 1 shift_000100 mixed_000100

private theorem check_000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100) (cross:=mixed_000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100) (ps:=profiles) box_000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw33,pw34,pw35,pw36] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_000101 : RayRectangle := box_00010.half true true

private def box_0001010 : RayRectangle := box_000101.half true false

private def pw37 := cornerPower qLo qHi (1828307/16777216:ℚ) (297990845773,297990845783) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (16508371/16777216:ℚ) (9747212120832,9747212120837) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (17046061/16777216:ℚ) (10255168644616,10255168644621) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw0,pw30,![pw37,pw38,pw39,pw37]⟩

private def pw40 := cornerPower qLo qHi (70011/8388608:ℚ) (5077126758,5077126761) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (7410043/8388608:ℚ) (8215223483047,8215223483061) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (7270021/8388608:ℚ) (7970542253206,7970542253222) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (2167163/8388608:ℚ) (1170473809076,1170473809096) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw21,pw30,![pw40,pw41,pw42,pw43]⟩

private def pw44 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.1)

private def pw45 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw45.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw46 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def pw47 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.1)

private def pw48 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.1)

private def pw49 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0001010 : Fin 3 → ℚ := ![(1199467/4194304:ℚ), (2496845/8388608:ℚ), (40823/524288:ℚ)]

private def mixed_0001010 : ℚ := (381733/524288:ℚ)

private def form_0001010 : CornerBilinear := cornerBilinearOf 1 shift_0001010 mixed_0001010

private theorem check_0001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001010) (cross:=mixed_0001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001010) (ps:=profiles) box_0001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt7 pt6 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw46,pw47,pw48,pw49] (by decide +kernel) (gx:=gap1Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_0001011 : RayRectangle := box_000101.half true true

private def box_00010110 : RayRectangle := box_0001011.half false false

private def box_000101100 : RayRectangle := box_00010110.half true false

private def box_0001011000 : RayRectangle := box_000101100.half false false

private def box_00010110000 : RayRectangle := box_0001011000.half false false

private theorem check_00010110000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010110000 :=
  adaptiveCornerCheck_omitted (r:=box_00010110000) (main:=1) ![⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (2962962962958,2962962963027),
    (1975308641971,1975308642033)⟩,⟨(299723761657,299723761667),
    (3376097236044,3376097236114),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010110001 : RayRectangle := box_0001011000.half false true

private def pw50 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (1616505/16777216:ℚ) (245161176831,245161176840) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (16296569/16777216:ℚ) (9549747379330,9549747379336) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (16733575/16777216:ℚ) (9958803233374,9958803233377) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (2140793/16777216:ℚ) (382660254704,382660254716) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw50,pw30,![pw51,pw52,pw53,pw54]⟩

private def pw55 := cornerPower qLo qHi (805969/16777216:ℚ) (81354760244,81354760250) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (16534609/16777216:ℚ) (9771777739850,9771777739854) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (16495535/16777216:ℚ) (9735202588133,9735202588138) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (1330257/16777216:ℚ) (180010606411,180010606419) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw50,pw44,![pw55,pw56,pw57,pw58]⟩

private def pw59 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw60 := cornerPower qLo qHi (351629/4194304:ℚ) (196638543446,196638543455) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (4021645/4194304:ℚ) (9355449323605,9355449323612) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (4104819/4194304:ℚ) (9663966398227,9663966398232) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (613773/4194304:ℚ) (475453097445,475453097457) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw59,pw30,![pw60,pw61,pw62,pw63]⟩

private def pw64 := cornerPower qLo qHi (609923/16777216:ℚ) (52303871365,52303871370) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (16338563/16777216:ℚ) (9588780117627,9588780117633) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (16167293/16777216:ℚ) (9429956795458,9429956795465) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (1658499/16777216:ℚ) (255332011184,255332011193) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw59,pw44,![pw64,pw65,pw66,pw67]⟩

private def pw68 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.1)

private def gap4Cap : ℚ := cornerBlendUpper qHi (-31/32:ℚ) (-15/16:ℚ) pw16.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-31/32:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw69 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.1)

private def pw70 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.1)

private def gap5Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw70.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw70 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw71 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (HlawkaLower.criticalCornerPowers.2.2.1.2.1)

private def shift_00010110001 : Fin 3 → ℚ := ![(80041/262144:ℚ), (85589/262144:ℚ), (145985/524288:ℚ)]

private def mixed_00010110001 : ℚ := (13943/16384:ℚ)

private def form_00010110001 : CornerBilinear := cornerBilinearOf 1 shift_00010110001 mixed_00010110001

private theorem check_00010110001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010110001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010110001) (cross:=mixed_00010110001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010110001) (ps:=profiles) box_00010110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt10 pt11 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw47,pw47,pw71] (by decide +kernel) (gx:=gap4Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private theorem check_0001011000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011000 :=
  adaptiveCornerCheck_split box_0001011000 false check_00010110000 check_00010110001

private def box_0001011001 : RayRectangle := box_000101100.half false true

private def pw72 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.1)

private def pw73 := cornerPower qLo qHi (62103/1048576:ℚ) (113364899346,113364899353) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (979607/1048576:ℚ) (8977749325740,8977749325749) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (986473/1048576:ℚ) (9077686464386,9077686464395) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (193175/1048576:ℚ) (684871187605,684871187620) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw72,pw30,![pw73,pw74,pw75,pw76]⟩

private def pw77 := cornerPower qLo qHi (240771/16777216:ℚ) (11987557413,11987557417) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (15969411/16777216:ℚ) (9247677426451,9247677426459) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (15487869/16777216:ℚ) (8809617629561,8809617629571) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (2337923/16777216:ℚ) (439994180794,439994180806) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw72,pw44,![pw77,pw78,pw79,pw80]⟩

private def gap6Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-7/8:ℚ) pw15.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw15 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw81 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (HlawkaLower.criticalCornerPowers.2.1.2.1)

private def pw82 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (HlawkaLower.criticalCornerPowers.2.1.1)

private def shift_0001011001 : Fin 3 → ℚ := ![(49713/131072:ℚ), (1660199/4194304:ℚ), (383435/524288:ℚ)]

private def mixed_0001011001 : ℚ := (10929/8192:ℚ)

private def form_0001011001 : CornerBilinear := cornerBilinearOf 1 shift_0001011001 mixed_0001011001

private theorem check_0001011001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001011001) (cross:=mixed_0001011001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001011001) (ps:=profiles) box_0001011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt12 pt13 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw47,pw47,pw82] (by decide +kernel) (gx:=gap6Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private theorem check_000101100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101100 :=
  adaptiveCornerCheck_split box_000101100 false check_0001011000 check_0001011001

private def box_000101101 : RayRectangle := box_00010110.half true true

private def box_0001011010 : RayRectangle := box_000101101.half false false

private def box_00010110100 : RayRectangle := box_0001011010.half true false

private theorem check_00010110100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010110100 :=
  adaptiveCornerCheck_omitted (r:=box_00010110100) (main:=1) ![⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(78251337374,78251337380),
    (1975308641971,1975308642033),
    (1316872427980,1316872428031)⟩,⟨(175838397709,175838397717),
    (2962962962958,2962962963027),
    (1316872427980,1316872428031)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010110101 : RayRectangle := box_0001011010.half true true

private theorem check_00010110101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010110101 :=
  adaptiveCornerCheck_omitted (r:=box_00010110101) (main:=1) ![⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(13717421123,13717421127),
    (1316872427980,1316872428031),
    (0,0)⟩,⟨(78251337374,78251337380),
    (2504042796019,2504042796085),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001011010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011010 :=
  adaptiveCornerCheck_split box_0001011010 true check_00010110100 check_00010110101

private def box_0001011011 : RayRectangle := box_000101101.half false true

private def box_00010110110 : RayRectangle := box_0001011011.half true false

private def pw83 := cornerPower qLo qHi (497593/33554432:ℚ) (12627015363,12627015366) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (33003449/33554432:ℚ) (9740992884642,9740992884647) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (32008263/33554432:ℚ) (9279565239667,9279565239675) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (2594745/33554432:ℚ) (173008795211,173008795218) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw59,pw69,![pw83,pw84,pw85,pw86]⟩

private def pw87 := cornerPower qLo qHi (6521/8388608:ℚ) (117965798,117965801) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (8119943/8388608:ℚ) (9497154703064,9497154703070) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (7608697/8388608:ℚ) (8567022475934,8567022475946) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (1042055/8388608:ℚ) (366726372049,366726372060) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw72,pw69,![pw87,pw88,pw89,pw90]⟩

private def pw91 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.1)

private def gap7Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw91.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw91 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00010110110 : Fin 3 → ℚ := ![(369763/524288:ℚ), (5958403/8388608:ℚ), (23605/4096:ℚ)]

private def mixed_00010110110 : ℚ := (214627/32768:ℚ)

private def form_00010110110 : CornerBilinear := cornerBilinearOf 1 shift_00010110110 mixed_00010110110

private theorem check_00010110110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010110110) (cross:=mixed_00010110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010110110) (ps:=profiles) box_00010110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt15 pt14 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw47,pw34,pw71] (by decide +kernel) (gx:=gap6Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_00010110111 : RayRectangle := box_0001011011.half true true

private def box_000101101110 : RayRectangle := box_00010110111.half true false

private def pw92 := cornerPower qLo qHi (182931/33554432:ℚ) (2585215099,2585215102) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (33213075/33554432:ℚ) (9839238547427,9839238547431) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (31798637/33554432:ℚ) (9183426988478,9183426988487) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (2280083/33554432:ℚ) (140955492739,140955492746) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw59,pw68,![pw92,pw93,pw94,pw95]⟩

private def pw96 := cornerPower qLo qHi (291983/33554432:ℚ) (5424446469,5424446472) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (32738161/33554432:ℚ) (9617182487428,9617182487434) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (30176399/33554432:ℚ) (8452029422016,8452029422029) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (3902321/33554432:ℚ) (330345505911,330345505921) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw72,pw68,![pw96,pw97,pw98,pw99]⟩

private def pw100 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.1)

private def pw101 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.1)

private def gap8Cap : ℚ := cornerBlendUpper qHi (-1/32:ℚ) (-1/64:ℚ) pw101.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((-1/64:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw101 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000101101110 : Fin 3 → ℚ := ![(622425/1048576:ℚ), (2563305/4194304:ℚ), (678927/262144:ℚ)]

private def mixed_000101101110 : ℚ := (48763/16384:ℚ)

private def form_000101101110 : CornerBilinear := cornerBilinearOf 1 shift_000101101110 mixed_000101101110

private theorem check_000101101110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000101101110) (cross:=mixed_000101101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000101101110) (ps:=profiles) box_000101101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt17 pt16 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw91,pw47,pw34,pw45] (by decide +kernel) (gx:=gap6Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private def box_000101101111 : RayRectangle := box_00010110111.half true true

private def box_0001011011110 : RayRectangle := box_000101101111.half false false

private theorem check_0001011011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011011110 :=
  adaptiveCornerCheck_omitted (r:=box_0001011011110) (main:=1) ![⟨(8790356821163,8790356821174),
    (9629511313651,9629511313660),
    (9440428223900,9440428223913)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4572473707,4572473710),
    (877914951986,877914952028),
    (0,0)⟩,⟨(204512365231,204512365239),
    (2740331535159,2740331535227),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001011011111 : RayRectangle := box_000101101111.half false true

private def pw102 := cornerPower qLo qHi (29/32:ℚ) (8555388077909,8555388077921) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (20617/33554432:ℚ) (81255771,81255774) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (33009527/33554432:ℚ) (9743836343686,9743836343690) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (30953609/33554432:ℚ) (8799644638875,8799644638885) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (3125111/33554432:ℚ) (232320114784,232320114793) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw102,pw68,![pw103,pw104,pw105,pw106]⟩

private def pw107 := cornerPower qLo qHi (0:ℚ) (0,0) (HlawkaLower.criticalCornerPowers.1.2.2.1)

private def pw108 := cornerPower qLo qHi (140677/16777216:ℚ) (5114821036,5114821039) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (16636539/16777216:ℚ) (9867427161428,9867427161432) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (15345029/16777216:ℚ) (8681189652010,8681189652021) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (1432187/16777216:ℚ) (202357175525,202357175533) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw102,pw107,![pw108,pw109,pw110,pw111]⟩

private def pw112 := cornerPower qLo qHi (624859/33554432:ℚ) (18116145957,18116145960) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (32929573/33554432:ℚ) (9706456112233,9706456112238) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (29984987/33554432:ℚ) (8367214051985,8367214051998) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (3569445/33554432:ℚ) (286810479112,286810479122) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw72,pw107,![pw112,pw113,pw114,pw115]⟩

private def gap9Cap : ℚ := cornerBlendUpper qHi (-29/32:ℚ) (-7/8:ℚ) pw15.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-29/32:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw15 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap10Cap : ℚ := 4*(pw100.cert.values.hi)

private theorem gap10 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((0:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_uniform pw100 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0001011011111 : Fin 3 → ℚ := ![(180783/524288:ℚ), (6534217/16777216:ℚ), (-16333/2048:ℚ)]

private def mixed_0001011011111 : ℚ := (-72139/8192:ℚ)

private def form_0001011011111 : CornerBilinear := cornerBilinearOf 1 shift_0001011011111 mixed_0001011011111

private theorem check_0001011011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011011111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001011011111) (cross:=mixed_0001011011111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001011011111) (ps:=profiles) box_0001011011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt20 pt18 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw91,pw47,pw16,pw45] (by decide +kernel) (gx:=gap9Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_000101101111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101101111 :=
  adaptiveCornerCheck_split box_000101101111 false check_0001011011110 check_0001011011111

private theorem check_00010110111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010110111 :=
  adaptiveCornerCheck_split box_00010110111 true check_000101101110 check_000101101111

private theorem check_0001011011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011011 :=
  adaptiveCornerCheck_split box_0001011011 true check_00010110110 check_00010110111

private theorem check_000101101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101101 :=
  adaptiveCornerCheck_split box_000101101 false check_0001011010 check_0001011011

private theorem check_00010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010110 :=
  adaptiveCornerCheck_split box_00010110 true check_000101100 check_000101101

private def box_00010111 : RayRectangle := box_0001011.half false true

private def pw116 := cornerPower qLo qHi (2399527/33554432:ℚ) (152837006529,152837006536) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (31154905/33554432:ℚ) (8890517144574,8890517144584) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (27565351/33554432:ℚ) (7322608474018,7322608474036) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (5989081/33554432:ℚ) (651373943768,651373943783) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw21,pw107,![pw116,pw117,pw118,pw119]⟩

private def gap11Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw31.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw31 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap12Cap : ℚ := 4*(pw44.cert.values.hi)

private theorem gap12 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_uniform pw44 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw120 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def shift_00010111 : Fin 3 → ℚ := ![(80621/524288:ℚ), (3729681/16777216:ℚ), (-986915/2097152:ℚ)]

private def mixed_00010111 : ℚ := (-8427/32768:ℚ)

private def form_00010111 : CornerBilinear := cornerBilinearOf 1 shift_00010111 mixed_00010111

private theorem check_00010111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010111) (cross:=mixed_00010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010111) (ps:=profiles) box_00010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt21 pt8 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw47,pw34,pw120] (by decide +kernel) (gx:=gap11Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private theorem check_0001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011 :=
  adaptiveCornerCheck_split box_0001011 false check_00010110 check_00010111

private theorem check_000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101 :=
  adaptiveCornerCheck_split box_000101 true check_0001010 check_0001011

private theorem check_00010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010 :=
  adaptiveCornerCheck_split box_00010 true check_000100 check_000101

private def box_00011 : RayRectangle := box_0001.half false true

private def pw121 := cornerPower qLo qHi (1521901/8388608:ℚ) (668438959051,668438959066) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (6866707/8388608:ℚ) (7281169934269,7281169934287) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (5716205/8388608:ℚ) (5444695677965,5444695677990) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (2672403/8388608:ℚ) (1631585093966,1631585093989) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw3,pw107,![pw121,pw122,pw123,pw124]⟩

private def gap13Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap14Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap14 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw125 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (HlawkaLower.criticalCornerPowers.2.1.2.2.1)

private def pw126 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.1)

private def shift_00011 : Fin 3 → ℚ := ![(506227/4194304:ℚ), (1656729/8388608:ℚ), (-4555469/8388608:ℚ)]

private def mixed_00011 : ℚ := (-15867/524288:ℚ)

private def form_00011 : CornerBilinear := cornerBilinearOf 1 shift_00011 mixed_00011

private theorem check_00011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011) (cross:=mixed_00011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011) (ps:=profiles) box_00011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt22 pt3 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw16,pw34,pw126] (by decide +kernel) (gx:=gap13Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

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

private def box_0010000000 : RayRectangle := box_001000000.half false false

private def box_00100000000 : RayRectangle := box_0010000000.half true false

private theorem check_00100000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000000 :=
  adaptiveCornerCheck_omitted (r:=box_00100000000) (main:=1) ![⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(13717421123,13717421127),
    (0,0),
    (1316872427980,1316872428031)⟩,⟨(13717421123,13717421127),
    (1975308641971,1975308642033),
    (1316872427980,1316872428031)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00100000001 : RayRectangle := box_0010000000.half true true

private theorem check_00100000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000001 :=
  adaptiveCornerCheck_omitted (r:=box_00100000001) (main:=1) ![⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(13717421123,13717421127),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000000 :=
  adaptiveCornerCheck_split box_0010000000 true check_00100000000 check_00100000001

private def box_0010000001 : RayRectangle := box_001000000.half false true

private def box_00100000010 : RayRectangle := box_0010000001.half true false

private def box_001000000100 : RayRectangle := box_00100000010.half false false

private theorem check_001000000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000000100 :=
  adaptiveCornerCheck_omitted (r:=box_001000000100) (main:=1) ![⟨(8790356821163,8790356821174),
    (9629511313651,9629511313660),
    (9440428223900,9440428223913)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(13717421123,13717421127),
    (0,0),
    (1316872427980,1316872428031)⟩,⟨(123456790122,123456790128),
    (2504042796019,2504042796085),
    (1316872427980,1316872428031)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001000000101 : RayRectangle := box_00100000010.half false true

private theorem check_001000000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000000101 :=
  adaptiveCornerCheck_omitted (r:=box_001000000101) (main:=1) ![⟨(8322777298077,8322777298090),
    (9440428223900,9440428223913),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(13717421123,13717421127),
    (0,0),
    (1316872427980,1316872428031)⟩,⟨(234754012125,234754012134),
    (2962962962958,2962962963027),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000010 :=
  adaptiveCornerCheck_split box_00100000010 false check_001000000100 check_001000000101

private def box_00100000011 : RayRectangle := box_0010000001.half true true

private theorem check_00100000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000011 :=
  adaptiveCornerCheck_omitted (r:=box_00100000011) (main:=1) ![⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(78251337374,78251337380),
    (2504042796019,2504042796085),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000001 :=
  adaptiveCornerCheck_split box_0010000001 true check_00100000010 check_00100000011

private theorem check_001000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000000 :=
  adaptiveCornerCheck_split box_001000000 false check_0010000000 check_0010000001

private def box_001000001 : RayRectangle := box_00100000.half true true

private def box_0010000010 : RayRectangle := box_001000001.half false false

private theorem check_0010000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000010 :=
  adaptiveCornerCheck_omitted (r:=box_0010000010) (main:=1) ![⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(123456790122,123456790128),
    (0,0),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010000011 : RayRectangle := box_001000001.half false true

private theorem check_0010000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000011 :=
  adaptiveCornerCheck_omitted (r:=box_0010000011) (main:=1) ![⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(0,0),
    (1975308641971,1975308642033),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000001 :=
  adaptiveCornerCheck_split box_001000001 false check_0010000010 check_0010000011

private theorem check_00100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000 :=
  adaptiveCornerCheck_split box_00100000 true check_001000000 check_001000001

private def box_00100001 : RayRectangle := box_0010000.half false true

private def box_001000010 : RayRectangle := box_00100001.half true false

private def box_0010000100 : RayRectangle := box_001000010.half false false

private def box_00100001000 : RayRectangle := box_0010000100.half true false

private def pw127 := cornerPower qLo qHi (85301/2097152:ℚ) (62492950241,62492950246) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (2077387/2097152:ℚ) (9851034559268,9851034559272) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (1854773/2097152:ℚ) (8231129934267,8231129934281) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (176843/2097152:ℚ) (198464872744,198464872752) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw72,pw69,![pw127,pw128,pw129,pw130]⟩

private def pw131 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw132 := cornerPower qLo qHi (1396637/33554432:ℚ) (64817997824,64817997829) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (32157795/33554432:ℚ) (9348368858005,9348368858012) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (28659613/33554432:ℚ) (7788654686323,7788654686339) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (4894819/33554432:ℚ) (473097160654,473097160667) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw131,pw107,![pw132,pw133,pw134,pw135]⟩

private def pw136 := cornerPower qLo qHi (1095859/16777216:ℚ) (132395909103,132395909110) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (16205645/16777216:ℚ) (9465436543119,9465436543125) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (14203059/16777216:ℚ) (7679748097068,7679748097085) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (2049869/16777216:ℚ) (357222727604,357222727615) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw131,pw69,![pw136,pw137,pw138,pw139]⟩

private def pw140 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def gap15Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-13/16:ℚ) pw140.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw140 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap16Cap : ℚ := 4*(pw68.cert.values.hi)

private theorem gap16 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_uniform pw68 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw141 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.1)

private def shift_00100001000 : Fin 3 → ℚ := ![(138399/524288:ℚ), (5347465/16777216:ℚ), (-987405/524288:ℚ)]

private def mixed_00100001000 : ℚ := (-13781/8192:ℚ)

private def form_00100001000 : CornerBilinear := cornerBilinearOf 1 shift_00100001000 mixed_00100001000

private theorem check_00100001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100001000) (cross:=mixed_00100001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100001000) (ps:=profiles) box_00100001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt24 pt25 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw47,pw141,pw71] (by decide +kernel) (gx:=gap15Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_00100001001 : RayRectangle := box_0010000100.half true true

private def box_001000010010 : RayRectangle := box_00100001001.half false false

private theorem check_001000010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000010010 :=
  adaptiveCornerCheck_omitted (r:=box_001000010010) (main:=1) ![⟨(7864698390614,7864698390629),
    (9248618931175,9248618931191),
    (9053944576526,9053944576545)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(234754012125,234754012134),
    (2962962962958,2962962963027),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001000010011 : RayRectangle := box_00100001001.half false true

private def pw142 := cornerPower qLo qHi (27/32:ℚ) (7639265736443,7639265736460) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (1772601/33554432:ℚ) (94576389960,94576389965) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (32830407/33554432:ℚ) (9660167567129,9660167567134) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (29035577/33554432:ℚ) (7951216117192,7951216117208) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (3470279/33554432:ℚ) (274284290708,274284290717) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw142,pw69,![pw143,pw144,pw145,pw146]⟩

private def pw147 := cornerPower qLo qHi (645447/8388608:ℚ) (171641501712,171641501719) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (8267449/8388608:ℚ) (9772048446363,9772048446368) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (7199047/8388608:ℚ) (7847564388462,7847564388477) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (665273/8388608:ℚ) (180072594318,180072594326) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw142,pw44,![pw147,pw148,pw149,pw150]⟩

private def pw151 := cornerPower qLo qHi (753951/8388608:ℚ) (219573332359,219573332367) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (8158945/8388608:ℚ) (9569557557843,9569557557849) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (7045407/8388608:ℚ) (7583776003730,7583776003747) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (818913/8388608:ℚ) (250305998556,250305998565) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw131,pw44,![pw151,pw152,pw153,pw154]⟩

private def gap17Cap : ℚ := cornerBlendUpper qHi (-27/32:ℚ) (-13/16:ℚ) pw140.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((-27/32:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw140 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap18Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw91.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw91 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001000010011 : Fin 3 → ℚ := ![(60035/262144:ℚ), (1224979/4194304:ℚ), (-171793/131072:ℚ)]

private def mixed_001000010011 : ℚ := (-14899/16384:ℚ)

private def form_001000010011 : CornerBilinear := cornerBilinearOf 1 shift_001000010011 mixed_001000010011

private theorem check_001000010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000010011) (cross:=mixed_001000010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000010011) (ps:=profiles) box_001000010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt28 pt26 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw47,pw15,pw45] (by decide +kernel) (gx:=gap17Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private theorem check_00100001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100001001 :=
  adaptiveCornerCheck_split box_00100001001 false check_001000010010 check_001000010011

private theorem check_0010000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000100 :=
  adaptiveCornerCheck_split box_0010000100 true check_00100001000 check_00100001001

private def box_0010000101 : RayRectangle := box_001000010.half false true

private def pw155 := cornerPower qLo qHi (3903299/33554432:ℚ) (330476736503,330476736514) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (31748285/33554432:ℚ) (9160389731726,9160389731735) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (26971971/33554432:ℚ) (7074350649173,7074350649193) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (4485309/33554432:ℚ) (411917361792,411917361804) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw21,pw44,![pw155,pw156,pw157,pw158]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-3/4:ℚ) pw31.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw31 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap20Cap : ℚ := 4*(pw69.cert.values.hi)

private theorem gap20 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_uniform pw69 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0010000101 : Fin 3 → ℚ := ![(22843/524288:ℚ), (2343009/16777216:ℚ), (116193/131072:ℚ)]

private def mixed_0010000101 : ℚ := (115395/65536:ℚ)

private def form_0010000101 : CornerBilinear := cornerBilinearOf 1 shift_0010000101 mixed_0010000101

private theorem check_0010000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010000101) (cross:=mixed_0010000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010000101) (ps:=profiles) box_0010000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt29 pt22 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw47,pw15,pw82] (by decide +kernel) (gx:=gap19Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_001000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000010 :=
  adaptiveCornerCheck_split box_001000010 false check_0010000100 check_0010000101

private def box_001000011 : RayRectangle := box_00100001.half true true

private def box_0010000110 : RayRectangle := box_001000011.half false false

private theorem check_0010000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000110 :=
  adaptiveCornerCheck_omitted (r:=box_0010000110) (main:=1) ![⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(123456790122,123456790128),
    (2962962962958,2962962963027),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010000111 : RayRectangle := box_001000011.half false true

private def pw159 := cornerPower qLo qHi (4718607/33554432:ℚ) (446388763400,446388763413) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (33030129/33554432:ℚ) (9753476816137,9753476816142) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (27787279/33554432:ℚ) (7416268376587,7416268376605) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (1572849/33554432:ℚ) (78250154579,78250154584) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw131,pw30,![pw159,pw160,pw161,pw162]⟩

private def pw163 := cornerPower qLo qHi (176195/1048576:ℚ) (591940437194,591940437208) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (1003453/1048576:ℚ) (9326585059098,9326585059105) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (831555/1048576:ℚ) (6924367607500,6924367607520) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (85949/1048576:ℚ) (189741175880,189741175889) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw21,pw30,![pw163,pw164,pw165,pw166]⟩

private def gap21Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw70.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw70 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw167 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0010000111 : Fin 3 → ℚ := ![(193219/1048576:ℚ), (2172287/8388608:ℚ), (-1072021/1048576:ℚ)]

private def mixed_0010000111 : ℚ := (-16069/32768:ℚ)

private def form_0010000111 : CornerBilinear := cornerBilinearOf 1 shift_0010000111 mixed_0010000111

private theorem check_0010000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010000111) (cross:=mixed_0010000111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010000111) (ps:=profiles) box_0010000111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt31 pt30 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw47,pw167,pw71] (by decide +kernel) (gx:=gap19Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_001000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000011 :=
  adaptiveCornerCheck_split box_001000011 false check_0010000110 check_0010000111

private theorem check_00100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100001 :=
  adaptiveCornerCheck_split box_00100001 true check_001000010 check_001000011

private theorem check_0010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000 :=
  adaptiveCornerCheck_split box_0010000 false check_00100000 check_00100001

private def box_0010001 : RayRectangle := box_001000.half true true

private def box_00100010 : RayRectangle := box_0010001.half false false

private def box_001000100 : RayRectangle := box_00100010.half false false

private def pw168 := cornerPower qLo qHi (3028431/33554432:ℚ) (221032236837,221032236846) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (34720305/33554432:ℚ) (10556276644862,10556276644869) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (32388559/33554432:ℚ) (9454917099693,9454917099700) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw0,pw30,![pw168,pw169,pw170,pw168]⟩

private def pw171 := cornerPower qLo qHi (819629/4194304:ℚ) (751958868791,751958868807) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (4423251/4194304:ℚ) (10878865235694,10878865235703) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (3965357/4194304:ℚ) (9148763467435,9148763467444) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw171,pw172,pw173,pw171]⟩

private def pw174 := cornerPower qLo qHi (3907377/33554432:ℚ) (331024140488,331024140499) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (33841359/33554432:ℚ) (10135870154325,10135870154329) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (31170353/33554432:ℚ) (8897505175521,8897505175531) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (1810225/33554432:ℚ) (97777758391,97777758397) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw59,pw30,![pw174,pw175,pw176,pw177]⟩

private def pw178 := cornerPower qLo qHi (3742147/16777216:ℚ) (927342014409,927342014427) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (17229373/16777216:ℚ) (10430512474797,10430512474803) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (15276483/16777216:ℚ) (8619807161360,8619807161372) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (2693571/16777216:ℚ) (550705370599,550705370613) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw59,pw13,![pw178,pw179,pw180,pw181]⟩

private def gap22Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-15/16:ℚ) pw16.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap23Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw45.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001000100 : Fin 3 → ℚ := ![(108973/524288:ℚ), (1993653/8388608:ℚ), (-2204505/2097152:ℚ)]

private def mixed_001000100 : ℚ := (-12079/32768:ℚ)

private def form_001000100 : CornerBilinear := cornerBilinearOf 1 shift_001000100 mixed_001000100

private theorem check_001000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000100) (cross:=mixed_001000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000100) (ps:=profiles) box_001000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt34 pt35 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw32,pw48,pw34,pw46] (by decide +kernel) (gx:=gap22Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private def box_001000101 : RayRectangle := box_00100010.half false true

private theorem check_001000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000101 :=
  adaptiveCornerCheck_omitted (r:=box_001000101) (main:=1) ![⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(234754012125,234754012134),
    (0,0),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100010 :=
  adaptiveCornerCheck_split box_00100010 false check_001000100 check_001000101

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

private def box_00100100 : RayRectangle := box_0010010.half false false

private def pw182 := cornerPower qLo qHi (870753/2097152:ℚ) (2482929860414,2482929860440) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (2274975/2097152:ℚ) (11376881250101,11376881250114) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (1919329/2097152:ℚ) (8689801907963,8689801907974) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw182,pw183,pw184,pw182]⟩

private def pw185 := cornerPower qLo qHi (14905023/33554432:ℚ) (2763324504740,2763324504767) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (35426625/33554432:ℚ) (10898663385804,10898663385813) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (29585087/33554432:ℚ) (8191037997189,8191037997203) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (12807871/33554432:ℚ) (2172966666096,2172966666121) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw59,pw3,![pw185,pw186,pw187,pw188]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw32.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw189 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.1)

private def shift_00100100 : Fin 3 → ℚ := ![(167027/1048576:ℚ), (218151/1048576:ℚ), (-489015/524288:ℚ)]

private def mixed_00100100 : ℚ := (-45713/262144:ℚ)

private def form_00100100 : CornerBilinear := cornerBilinearOf 1 shift_00100100 mixed_00100100

private theorem check_00100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100100) (cross:=mixed_00100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100100) (ps:=profiles) box_00100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt37 pt36 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw189,pw35,pw34,pw33] (by decide +kernel) (gx:=gap22Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_00100101 : RayRectangle := box_0010010.half false true

private theorem check_00100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100101 :=
  adaptiveCornerCheck_omitted (r:=box_00100101) (main:=1) ![⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(1339159542896,1339159542917),
    (2962962962958,2962962963027),
    (6165745954114,6165745954171)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010 :=
  adaptiveCornerCheck_split box_0010010 false check_00100100 check_00100101

private def box_0010011 : RayRectangle := box_001001.half false true

private def box_00100110 : RayRectangle := box_0010011.half true false

private theorem check_00100110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100110 :=
  adaptiveCornerCheck_omitted (r:=box_00100110) (main:=1) ![⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1582545579396,1582545579418),
    (4444444444440,4444444444509),
    (5634096291049,5634096291111)⟩,⟨(370370370368,370370370380),
    (0,0),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00100111 : RayRectangle := box_0010011.half true true

private theorem check_00100111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100111 :=
  adaptiveCornerCheck_omitted (r:=box_00100111) (main:=1) ![⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(1111111111109,1111111111128),
    (2962962962958,2962962963027),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010011 :=
  adaptiveCornerCheck_split box_0010011 true check_00100110 check_00100111

private theorem check_001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001 :=
  adaptiveCornerCheck_split box_001001 false check_0010010 check_0010011

private theorem check_00100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100 :=
  adaptiveCornerCheck_split box_00100 true check_001000 check_001001

private def box_00101 : RayRectangle := box_0010.half false true

private def box_001010 : RayRectangle := box_00101.half true false

private def box_0010100 : RayRectangle := box_001010.half false false

private def box_00101000 : RayRectangle := box_0010100.half true false

private def pw190 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw191 := cornerPower qLo qHi (2102589/16777216:ℚ) (371893418836,371893418847) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (14674627/16777216:ℚ) (8087791623241,8087791623255) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (12588349/16777216:ℚ) (6342699717736,6342699717758) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (4188867/16777216:ℚ) (1108829134481,1108829134500) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw190,pw107,![pw191,pw192,pw193,pw194]⟩

private def pw195 := cornerPower qLo qHi (1880481/8388608:ℚ) (934742837948,934742837966) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (7556703/8388608:ℚ) (8474420099054,8474420099067) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (6074785/8388608:ℚ) (5995884513130,5995884513153) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (1265247/8388608:ℚ) (498804302065,498804302078) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw190,pw30,![pw195,pw196,pw197,pw198]⟩

private def pw199 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.1)

private def gap25Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-5/8:ℚ) pw199.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw199 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap26Cap : ℚ := 4*(pw44.cert.values.hi)

private theorem gap26 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_uniform pw44 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_00101000 : Fin 3 → ℚ := ![(291501/2097152:ℚ), (3543783/16777216:ℚ), (-1609759/2097152:ℚ)]

private def mixed_00101000 : ℚ := (-78033/262144:ℚ)

private def form_00101000 : CornerBilinear := cornerBilinearOf 1 shift_00101000 mixed_00101000

private theorem check_00101000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00101000) (cross:=mixed_00101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00101000) (ps:=profiles) box_00101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt32 pt39 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw32,pw34,pw167,pw32] (by decide +kernel) (gx:=gap25Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private def box_00101001 : RayRectangle := box_0010100.half true true

private def pw200 := cornerPower qLo qHi (9210867/33554432:ℚ) (1288616791793,1288616791814) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (32732173/33554432:ℚ) (9614394626370,9614394626376) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (25988083/33554432:ℚ) (6669722450700,6669722450721) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (822259/33554432:ℚ) (27992101940,27992101944) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw21,pw13,![pw200,pw201,pw202,pw203]⟩

private def pw204 := cornerPower qLo qHi (11159887/33554432:ℚ) (1746807823457,1746807823481) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (30783153/33554432:ℚ) (8722964209778,8722964209789) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (23742799/33554432:ℚ) (5779764478760,5779764478785) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (1423025/33554432:ℚ) (66769750116,66769750121) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw190,pw13,![pw204,pw205,pw206,pw207]⟩

private def pw208 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_00101001 : Fin 3 → ℚ := ![(69701/524288:ℚ), (3801515/16777216:ℚ), (-1867491/2097152:ℚ)]

private def mixed_00101001 : ℚ := (-8167/32768:ℚ)

private def form_00101001 : CornerBilinear := cornerBilinearOf 1 shift_00101001 mixed_00101001

private theorem check_00101001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00101001) (cross:=mixed_00101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00101001) (ps:=profiles) box_00101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt41 pt40 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw208,pw47,pw140,pw71] (by decide +kernel) (gx:=gap25Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private theorem check_0010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010100 :=
  adaptiveCornerCheck_split box_0010100 true check_00101000 check_00101001

private def box_0010101 : RayRectangle := box_001010.half false true

private def pw209 := cornerPower qLo qHi (13146307/33554432:ℚ) (2264673808379,2264673808404) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (28796733/33554432:ℚ) (7847799794601,7847799794617) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (21534915/33554432:ℚ) (4951371996006,4951371996033) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (3630909/33554432:ℚ) (294677508270,294677508280) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw209,pw210,pw211,pw212]⟩

private def gap27Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap28Cap : ℚ := 4*(pw30.cert.values.hi)

private theorem gap28 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_uniform pw30 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw213 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw214 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.1)

private def shift_0010101 : Fin 3 → ℚ := ![(107363/1048576:ℚ), (789977/4194304:ℚ), (-3280375/4194304:ℚ)]

private def mixed_0010101 : ℚ := (-51997/262144:ℚ)

private def form_0010101 : CornerBilinear := cornerBilinearOf 1 shift_0010101 mixed_0010101

private theorem check_0010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010101) (cross:=mixed_0010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010101) (ps:=profiles) box_0010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt42 pt23 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw213,pw16,pw214,pw208] (by decide +kernel) (gx:=gap27Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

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

private def pw215 := cornerPower qLo qHi (7293661/8388608:ℚ) (8011660191173,8011660191188) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (9483555/8388608:ℚ) (12146434432021,12146434432040) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw215,pw216,pw215,pw215]⟩

private def pw217 := cornerPower qLo qHi (992757/2097152:ℚ) (3056503250683,3056503250710) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (2152971/2097152:ℚ) (10425134862905,10425134862910) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (1779189/2097152:ℚ) (7705862875402,7705862875418) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (730613/2097152:ℚ) (1880088481336,1880088481360) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw72,pw3,![pw217,pw218,pw219,pw220]⟩

private def pw221 := cornerPower qLo qHi (7804169/8388608:ℚ) (8918471914568,8918471914577) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (8973047/8388608:ℚ) (11126542218630,11126542218641) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (6755593/8388608:ℚ) (7095314413933,7095314413953) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw72,pw0,![pw221,pw222,pw223,pw223]⟩

private def gap29Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-7/8:ℚ) pw15.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw15 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap30Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001100 : Fin 3 → ℚ := ![(14691/131072:ℚ), (797749/4194304:ℚ), (-1893433/2097152:ℚ)]

private def mixed_001100 : ℚ := (-5623/65536:ℚ)

private def form_001100 : CornerBilinear := cornerBilinearOf 1 shift_001100 mixed_001100

private theorem check_001100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001100) (cross:=mixed_001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001100) (ps:=profiles) box_001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt44 pt45 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw17,pw16,pw15] (by decide +kernel) (gx:=gap29Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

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

private def pw224 := cornerPower qLo qHi (14148457/33554432:ℚ) (2544335492156,2544335492183) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (19405975/33554432:ℚ) (4198296005765,4198296005792) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (47702889/33554432:ℚ) (17465218073428,17465218073497) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw107,pw0,![pw224,pw224,pw225,pw226]⟩

private def pw227 := cornerPower qLo qHi (14089357/33554432:ℚ) (2527511054955,2527511054982) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (19465075/33554432:ℚ) (4218578930001,4218578930028) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw107,pw107,![pw227,pw228,pw227,pw228]⟩

private def gap31Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap31 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw229 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (HlawkaLower.criticalCornerPowers.2.2.1.1)

private def pw230 := cornerPower (2-qHi) (2-qLo) (16/23:ℚ) (8601750288023,8601750288059) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.1)

private def shift_010 : Fin 3 → ℚ := ![(386855/8388608:ℚ), (2687859/16777216:ℚ), (-5730299/8388608:ℚ)]

private def mixed_010 : ℚ := (-684631/8388608:ℚ)

private def form_010 : CornerBilinear := cornerBilinearOf 1 shift_010 mixed_010

private theorem check_010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010) (cross:=mixed_010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010) (ps:=profiles) box_010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt23 pt47 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw229,pw167,pw15,pw230] (by decide +kernel) (gx:=gap14Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def pw231 := cornerPower qLo qHi (2583443/4194304:ℚ) (4639029927961,4639029927988) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (3708013/4194304:ℚ) (8225739207207,8225739207221) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (486291/4194304:ℚ) (328737818853,328737818864) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw231,pw232,pw231,pw233]⟩

private def pw234 := cornerPower qLo qHi (2501837/8388608:ℚ) (1469642639514,1469642639536) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (5886771/8388608:ℚ) (5704433814421,5704433814445) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (4598989/8388608:ℚ) (3857279899690,3857279899718) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (3789619/8388608:ℚ) (2838169928714,2838169928741) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw13,pw107,![pw234,pw235,pw236,pw237]⟩

private def pw238 := cornerPower qLo qHi (24841713/33554432:ℚ) (6209463219116,6209463219139) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (25489935/33554432:ℚ) (6468228184219,6468228184241) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (16453105/33554432:ℚ) (3231847805405,3231847805432) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (324111/33554432:ℚ) (6400466246,6400466249) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw238,pw239,pw240,pw241]⟩

private def gap32Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap32 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw242 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.1)

private def shift_01100 : Fin 3 → ℚ := ![(2145/32768:ℚ), (712531/4194304:ℚ), (-3350091/4194304:ℚ)]

private def mixed_01100 : ℚ := (-254425/2097152:ℚ)

private def form_01100 : CornerBilinear := cornerBilinearOf 1 shift_01100 mixed_01100

private theorem check_01100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100) (cross:=mixed_01100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100) (ps:=profiles) box_01100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt49 pt50 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw31,pw141,pw242,pw189] (by decide +kernel) (gx:=gap2Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private def box_01101 : RayRectangle := box_0110.half true true

private def pw243 := cornerPower qLo qHi (4495885/4194304:ℚ) (11163361863308,11163361863319) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (3892723/4194304:ℚ) (8884583343035,8884583343045) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (2398733/4194304:ℚ) (4124435142200,4124435142228) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw243,pw244,pw245,pw245]⟩

private def pw246 := cornerPower qLo qHi (40320841/33554432:ℚ) (13379744415559,13379744415588) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (26788023/33554432:ℚ) (6998033879183,6998033879203) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (15155017/33554432:ℚ) (2837143512697,2837143512724) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw246,pw247,pw248,pw248]⟩

private def pw249 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.1)

private def pw250 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_01101 : Fin 3 → ℚ := ![(199727/4194304:ℚ), (1710027/8388608:ℚ), (-227191/262144:ℚ)]

private def mixed_01101 : ℚ := (-22449/262144:ℚ)

private def form_01101 : CornerBilinear := cornerBilinearOf 1 shift_01101 mixed_01101

private theorem check_01101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101) (cross:=mixed_01101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101) (ps:=profiles) box_01101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt49 pt52 pt51 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw249,pw16,pw199,pw250] (by decide +kernel) (gx:=gap2Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private theorem check_0110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_split box_0110 true check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half false true

private def pw251 := cornerPower qLo qHi (44796229/33554432:ℚ) (15808818883097,15808818883149) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (22312635/33554432:ℚ) (5237767077349,5237767077375) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (11241797/33554432:ℚ) (1767172223287,1767172223311) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw107,pw0,![pw251,pw252,pw253,pw253]⟩

private def gap33Cap : ℚ := 4*(pw30.cert.values.hi)

private theorem gap33 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_uniform pw30 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap34Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap34 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw254 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def shift_0111 : Fin 3 → ℚ := ![(112295/4194304:ℚ), (2687859/16777216:ℚ), (-1741207/2097152:ℚ)]

private def mixed_0111 : ℚ := (-393379/4194304:ℚ)

private def form_0111 : CornerBilinear := cornerBilinearOf 1 shift_0111 mixed_0111

private theorem check_0111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111) (cross:=mixed_0111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111) (ps:=profiles) box_0111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt50 pt53 pt48 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw254,pw140,pw36,pw250] (by decide +kernel) (gx:=gap33Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

private theorem check_011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 false check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 true check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def pw255 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw256 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pt55 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw255,pw255,pw255,pw256]⟩

private def pw257 := cornerPower qLo qHi (8222183/4194304:ℚ) (29062147577618,29062147577829) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (166425/4194304:ℚ) (60085271892,60085271897) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw257,pw258,pw258,pw258]⟩

private def gap35Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap35 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw259 := cornerPower (2-qHi) (2-qLo) (32/63:ℚ) (7549181744902,7549181744960) (by decide +kernel)

private def pw260 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_1 : Fin 3 → ℚ := ![(-1601265/33554432:ℚ), (726665/8388608:ℚ), (-12695127/16777216:ℚ)]

private def mixed_1 : ℚ := (-6806773/33554432:ℚ)

private def form_1 : CornerBilinear := cornerBilinearOf 1 shift_1 mixed_1

private theorem check_1 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1) (cross:=mixed_1)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1) (ps:=profiles) box_1 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt54 pt55 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw259,pw242,pw250,pw260] (by decide +kernel) (gx:=gap34Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private theorem check_root : AdaptiveCornerCheck 1 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 10 → Fin 4 → ℚ := ![![(367/3960:ℚ), (3593/7920:ℚ), (3593/7920:ℚ), (0:ℚ)], ![(367/4000:ℚ), (3593/8000:ℚ), (3593/8000:ℚ), (1/100:ℚ)], ![(367/3960:ℚ), (1181/2640:ℚ), (3643/7920:ℚ), (0:ℚ)], ![(367/4000:ℚ), (3543/8000:ℚ), (3643/8000:ℚ), (1/100:ℚ)], ![(607/7920:ℚ), (7313/15840:ℚ), (7313/15840:ℚ), (0:ℚ)], ![(607/8000:ℚ), (7313/16000:ℚ), (7313/16000:ℚ), (1/100:ℚ)], ![(59/660:ℚ), (1181/2640:ℚ), (1223/2640:ℚ), (0:ℚ)], ![(177/2000:ℚ), (3543/8000:ℚ), (3669/8000:ℚ), (1/100:ℚ)], ![(607/7920:ℚ), (911/1980:ℚ), (1223/2640:ℚ), (0:ℚ)], ![(607/8000:ℚ), (911/2000:ℚ), (3669/8000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 10 → Fin 3 → ℚ := ![![(3593/7920:ℚ), (3593/7920:ℚ), (367/3960:ℚ)], ![(3760388803/8388608000:ℚ), (3776740193/8388608000:ℚ), (212869751/2097152000:ℚ)], ![(3643/7920:ℚ), (1181/2640:ℚ), (367/3960:ℚ)], ![(3810649263/8388608000:ℚ), (1863238109/4194304000:ℚ), (851482519/8388608000:ℚ)], ![(7313/15840:ℚ), (7313/15840:ℚ), (607/7920:ℚ)], ![(3825510609/8388608000:ℚ), (3844615349/8388608000:ℚ), (359241021/4194304000:ℚ)], ![(1223/2640:ℚ), (1181/2640:ℚ), (59/660:ℚ)], ![(3837909879/8388608000:ℚ), (3726473823/8388608000:ℚ), (412112149/4194304000:ℚ)], ![(1223/2640:ℚ), (911/1980:ℚ), (607/7920:ℚ)], ![(3838635829/8388608000:ℚ), (3831488159/8388608000:ℚ), (179621003/2097152000:ℚ)]]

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


end HlawkaExplicitHighZeroBox10101010Ray1
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaExplicitHighZeroBox1001100Ray1

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(811/7920:ℚ), (17/40:ℚ), (3743/7920:ℚ), (0:ℚ)],![(3743/7920:ℚ), (17/40:ℚ), (811/7920:ℚ)]⟩,
  ⟨![(811/8000:ℚ), (1683/4000:ℚ), (3743/8000:ℚ), (1/100:ℚ)],![(971846817/2097152000:ℚ), (3571556151/8388608000:ℚ), (929664581/8388608000:ℚ)]⟩,
  ⟨![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)]⟩,
  ⟨![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(995046561/2097152000:ℚ), (347875717/838860800:ℚ), (464832293/4194304000:ℚ)]⟩,
  ⟨![(289/3168:ℚ), (17/40:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (17/40:ℚ), (289/3168:ℚ)]⟩,
  ⟨![(289/3200:ℚ), (1683/4000:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(995046561/2097152000:ℚ), (1785778073/4194304000:ℚ), (83686561/838860800:ℚ)]⟩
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

private def pw1 := cornerPower qLo qHi (15847165/16777216:ℚ) (9135727726004,9135727726012) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (17707267/16777216:ℚ) (10892768419664,10892768419673) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw2,pw1]⟩

private def pw3 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw4 := cornerPower qLo qHi (24226959/33554432:ℚ) (5967679480998,5967679481022) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (32615567/33554432:ℚ) (9560165322983,9560165322989) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (34493297/33554432:ℚ) (10447093566370,10447093566376) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.1)

private def pw8 := cornerPower qLo qHi (14856717/16777216:ℚ) (8247430475276,8247430475289) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (16600563/16777216:ℚ) (9833628619872,9833628619876) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (16953869/16777216:ℚ) (10167399281901,10167399281906) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (11124655/16777216:ℚ) (5214225870806,5214225870832) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (15318959/16777216:ℚ) (8657825197461,8657825197473) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (16138321/16777216:ℚ) (9403187180849,9403187180856) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (13221807/16777216:ℚ) (6855968013948,6855968013969) (by decide +kernel)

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

private def shift_0000000 : Fin 3 → ℚ := ![(32311/524288:ℚ), (1429399/8388608:ℚ), (-3247091/4194304:ℚ)]

private def mixed_0000000 : ℚ := (3247/524288:ℚ)

private def form_0000000 : CornerBilinear := cornerBilinearOf 1 shift_0000000 mixed_0000000

private theorem check_0000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000000) (cross:=mixed_0000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000000) (ps:=profiles) box_0000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw19,pw20,pw21,pw22] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_0000001 : RayRectangle := box_000000.half true true

private def box_00000010 : RayRectangle := box_0000001.half false false

private def box_000000100 : RayRectangle := box_00000010.half true false

private def pw23 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw24 := cornerPower qLo qHi (20531949/33554432:ℚ) (4590883281639,4590883281666) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (33114861/33554432:ℚ) (9793163174432,9793163174436) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (33994003/33554432:ℚ) (10208427967595,10208427967600) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw23,![pw24,pw25,pw26,pw24]⟩

private def pw27 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw28 := cornerPower qLo qHi (23238075/33554432:ℚ) (5586240653579,5586240653604) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (31626683/33554432:ℚ) (9104841999036,9104841999044) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (33385029/33554432:ℚ) (9920099778169,9920099778172) (by decide +kernel)

private def pw31 := cornerPower qLo qHi (25335227/33554432:ℚ) (6406116102883,6406116102906) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw27,pw3,![pw28,pw29,pw30,pw31]⟩

private def pw32 := cornerPower qLo qHi (19545531/33554432:ℚ) (4246249107215,4246249107243) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (32128443/33554432:ℚ) (9334848434429,9334848434436) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (32883269/33554432:ℚ) (9684832242732,9684832242737) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (21642683/33554432:ℚ) (4990702179392,4990702179418) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw27,pw23,![pw32,pw33,pw34,pw35]⟩

private def pw36 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.1)

private def pw37 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.1)

private def gap2Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-15/16:ℚ) pw37.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw37 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw38 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.1)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-5/8:ℚ) pw38.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw38 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw39 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.1)

private def shift_000000100 : Fin 3 → ℚ := ![(9311/131072:ℚ), (3248707/16777216:ℚ), (-779201/1048576:ℚ)]

private def mixed_000000100 : ℚ := (1233/65536:ℚ)

private def form_000000100 : CornerBilinear := cornerBilinearOf 1 shift_000000100 mixed_000000100

private theorem check_000000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000000100) (cross:=mixed_000000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000000100) (ps:=profiles) box_000000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw20,pw22,pw39] (by decide +kernel) (gx:=gap2Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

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

private def pw40 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (20038701/33554432:ℚ) (4417312029129,4417312029157) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (32621613/33554432:ℚ) (9562974319168,9562974319174) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (33438675/33554432:ℚ) (9945376726331,9945376726334) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (21087277/33554432:ℚ) (4789238704729,4789238704755) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw40,pw23,![pw41,pw42,pw43,pw44]⟩

private def pw45 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (HlawkaLower.criticalCornerPowers.1.1)

private def pw46 := cornerPower qLo qHi (16379483/33554432:ℚ) (3208957028921,3208957028948) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (33156699/33554432:ℚ) (9812780978255,9812780978259) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (32903589/33554432:ℚ) (9694319447877,9694319447882) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (17428059/33554432:ℚ) (3540599384089,3540599384117) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw40,pw45,![pw46,pw47,pw48,pw49]⟩

private def pw50 := cornerPower qLo qHi (15888537/33554432:ℚ) (3057852926826,3057852926853) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (32665753/33554432:ℚ) (9583491169299,9583491169304) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (32345959/33554432:ℚ) (9435214317499,9435214317505) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (17985689/33554432:ℚ) (3721825426382,3721825426410) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw27,pw45,![pw50,pw51,pw52,pw53]⟩

private def pw54 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.1)

private def gap4Cap : ℚ := cornerBlendUpper qHi (-31/32:ℚ) (-15/16:ℚ) pw37.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-31/32:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw37 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw55 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.1)

private def gap5Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-1/2:ℚ) pw55.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw55 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw56 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (HlawkaLower.criticalCornerPowers.2.2.1.1)

private def shift_0000001011 : Fin 3 → ℚ := ![(21119/262144:ℚ), (3576277/16777216:ℚ), (-746561/1048576:ℚ)]

private def mixed_0000001011 : ℚ := (139/4096:ℚ)

private def form_0000001011 : CornerBilinear := cornerBilinearOf 1 shift_0000001011 mixed_0000001011

private theorem check_0000001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000001011) (cross:=mixed_0000001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000001011) (ps:=profiles) box_0000001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt8 pt6 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw38,pw20,pw20,pw56] (by decide +kernel) (gx:=gap4Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private theorem check_000000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000101 :=
  adaptiveCornerCheck_split box_000000101 false check_0000001010 check_0000001011

private theorem check_00000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010 :=
  adaptiveCornerCheck_split box_00000010 true check_000000100 check_000000101

private def box_00000011 : RayRectangle := box_0000001.half false true

private def pw57 := cornerPower qLo qHi (14907229/33554432:ℚ) (2763972754757,2763972754784) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (31684445/33554432:ℚ) (9131212103619,9131212103627) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (31230115/33554432:ℚ) (8924558089280,8924558089289) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (19101533/33554432:ℚ) (4094385502728,4094385502756) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw7,pw45,![pw57,pw58,pw59,pw60]⟩

private def gap6Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-7/8:ℚ) pw16.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap7Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw55.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw55 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw61 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.1)

private def pw62 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def shift_00000011 : Fin 3 → ℚ := ![(41091/524288:ℚ), (3470767/16777216:ℚ), (-3043379/4194304:ℚ)]

private def mixed_00000011 : ℚ := (7457/262144:ℚ)

private def form_00000011 : CornerBilinear := cornerBilinearOf 1 shift_00000011 mixed_00000011

private theorem check_00000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00000011) (cross:=mixed_00000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00000011) (ps:=profiles) box_00000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt9 pt3 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw61,pw20,pw20,pw62] (by decide +kernel) (gx:=gap6Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private theorem check_0000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001 :=
  adaptiveCornerCheck_split box_0000001 false check_00000010 check_00000011

private theorem check_000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000 :=
  adaptiveCornerCheck_split box_000000 true check_0000000 check_0000001

private def box_000001 : RayRectangle := box_00000.half false true

private def pw63 := cornerPower qLo qHi (13866269/16777216:ℚ) (7393125317821,7393125317839) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (15493859/16777216:ℚ) (8815018457322,8815018457333) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (18060573/16777216:ℚ) (11239247409612,11239247409624) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw63,pw63,pw64,pw65]⟩

private def pw66 := cornerPower qLo qHi (12947369/33554432:ℚ) (2210597366753,2210597366779) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (29724585/33554432:ℚ) (8252336687033,8252336687046) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (28995671/33554432:ℚ) (7933902586536,7933902586551) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (21335977/33554432:ℚ) (4879071278524,4879071278551) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw3,pw45,![pw66,pw67,pw68,pw69]⟩

private def gap8Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw18.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw70 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (HlawkaLower.criticalCornerPowers.1.2.2.2.1)

private def gap9Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw55.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw55 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw71 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw72 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_000001 : Fin 3 → ℚ := ![(19791/262144:ℚ), (413309/2097152:ℚ), (-6270345/8388608:ℚ)]

private def mixed_000001 : ℚ := (5259/262144:ℚ)

private def form_000001 : CornerBilinear := cornerBilinearOf 1 shift_000001 mixed_000001

private theorem check_000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000001) (cross:=mixed_000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000001) (ps:=profiles) box_000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt10 pt11 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw71,pw19,pw20,pw72] (by decide +kernel) (gx:=gap8Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_00000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000 :=
  adaptiveCornerCheck_split box_00000 false check_000000 check_000001

private def box_00001 : RayRectangle := box_0000.half false true

private def pw73 := cornerPower qLo qHi (23202319/33554432:ℚ) (5572623326202,5572623326227) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (27129329/33554432:ℚ) (7139877841243,7139877841262) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (39979535/33554432:ℚ) (13200682456173,13200682456201) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw45,pw0,![pw73,pw73,pw74,pw75]⟩

private def pw76 := cornerPower qLo qHi (4315041/16777216:ℚ) (1162230285711,1162230285730) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (12703649/16777216:ℚ) (6435023606900,6435023606922) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (12462175/16777216:ℚ) (6242234106440,6242234106463) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw45,pw45,![pw76,pw77,pw78,pw77]⟩

private def pw79 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw80 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.1)

private def shift_00001 : Fin 3 → ℚ := ![(89949/4194304:ℚ), (2626351/16777216:ℚ), (-5757765/8388608:ℚ)]

private def mixed_00001 : ℚ := (53233/524288:ℚ)

private def form_00001 : CornerBilinear := cornerBilinearOf 1 shift_00001 mixed_00001

private theorem check_00001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00001) (cross:=mixed_00001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00001) (ps:=profiles) box_00001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt12 pt13 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw79,pw71,pw37,pw80] (by decide +kernel) (gx:=gap7Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_0000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_split box_0000 false check_00000 check_00001

private def box_0001 : RayRectangle := box_000.half true true

private def box_00010 : RayRectangle := box_0001.half false false

private def box_000100 : RayRectangle := box_00010.half true false

private def box_0001000 : RayRectangle := box_000100.half false false

private def box_00010000 : RayRectangle := box_0001000.half false false

private def box_000100000 : RayRectangle := box_00010000.half true false

private def box_0001000000 : RayRectangle := box_000100000.half false false

private theorem check_0001000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000000 :=
  adaptiveCornerCheck_omitted (r:=box_0001000000) (main:=1) ![⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2697513854924,2697513854951),
    (6666666666663,6666666666715),
    (5634096291049,5634096291111)⟩,⟨(2851796025968,2851796025995),
    (6907329645557,6907329645606),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001000001 : RayRectangle := box_000100000.half false true

private theorem check_0001000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000001 :=
  adaptiveCornerCheck_omitted (r:=box_0001000001) (main:=1) ![⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2697513854924,2697513854951),
    (6666666666663,6666666666715),
    (5634096291049,5634096291111)⟩,⟨(3169748692871,3169748692899),
    (7142184228789,7142184228836),
    (5904169184603,5904169184663)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100000 :=
  adaptiveCornerCheck_split box_000100000 false check_0001000000 check_0001000001

private def box_000100001 : RayRectangle := box_00010000.half true true

private theorem check_000100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100001 :=
  adaptiveCornerCheck_omitted (r:=box_000100001) (main:=1) ![⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1582545579396,1582545579418),
    (5634096291049,5634096291111),
    (4444444444440,4444444444509)⟩,⟨(1840611287094,1840611287117),
    (6165745954114,6165745954171),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000 :=
  adaptiveCornerCheck_split box_00010000 true check_000100000 check_000100001

private def box_00010001 : RayRectangle := box_0001000.half false true

private def box_000100010 : RayRectangle := box_00010001.half true false

private def pw81 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.1)

private def pw82 := cornerPower qLo qHi (12277759/33554432:ℚ) (2032153808898,2032153808923) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (33249279/33554432:ℚ) (9856243145464,9856243145468) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (31762433/33554432:ℚ) (9166860626265,9166860626273) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (14374911/33554432:ℚ) (2609182233871,2609182233898) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw27,pw81,![pw82,pw83,pw84,pw85]⟩

private def pw86 := cornerPower qLo qHi (11304721/33554432:ℚ) (1782875428672,1782875428696) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (32276241/33554432:ℚ) (9403002020273,9403002020280) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (30638319/33554432:ℚ) (8658004800877,8658004800888) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (15499025/33554432:ℚ) (2939892438062,2939892438089) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw7,pw81,![pw86,pw87,pw88,pw89]⟩

private def pw90 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap10Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-3/8:ℚ) pw90.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw90 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw91 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_000100010 : Fin 3 → ℚ := ![(25087/262144:ℚ), (3999221/16777216:ℚ), (-173697/262144:ℚ)]

private def mixed_000100010 : ℚ := (4135/65536:ℚ)

private def form_000100010 : CornerBilinear := cornerBilinearOf 1 shift_000100010 mixed_000100010

private theorem check_000100010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100010) (cross:=mixed_000100010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100010) (ps:=profiles) box_000100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt15 pt10 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw55,pw20,pw19,pw91] (by decide +kernel) (gx:=gap6Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_000100011 : RayRectangle := box_00010001.half true true

private def box_0001000110 : RayRectangle := box_000100011.half false false

private theorem check_0001000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000110 :=
  adaptiveCornerCheck_omitted (r:=box_0001000110) (main:=1) ![⟨(8790356821163,8790356821174),
    (9629511313651,9629511313660),
    (9440428223900,9440428223913)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1582545579396,1582545579418),
    (5634096291049,5634096291111),
    (4444444444440,4444444444509)⟩,⟨(2254005459782,2254005459808),
    (6419674209098,6419674209153),
    (5064145854069,5064145854135)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001000111 : RayRectangle := box_000100011.half false true

private def pw92 := cornerPower qLo qHi (29/32:ℚ) (8555388077909,8555388077921) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (11791019/33554432:ℚ) (1905953612784,1905953612808) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (32762539/33554432:ℚ) (9628535345455,9628535345460) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (31200597/33554432:ℚ) (8911192165950,8911192165959) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (14936747/33554432:ℚ) (2772652243275,2772652243302) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw92,pw81,![pw93,pw94,pw95,pw96]⟩

private def pw97 := cornerPower qLo qHi (2062851/8388608:ℚ) (1082445181437,1082445181456) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (8354307/8388608:ℚ) (9935268470234,9935268470238) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (7636477/8388608:ℚ) (8616651317749,8616651317761) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (2849283/8388608:ℚ) (1806030160788,1806030160812) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw92,pw70,![pw97,pw98,pw99,pw100]⟩

private def pw101 := cornerPower qLo qHi (7772781/33554432:ℚ) (984631860179,984631860198) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (32938605/33554432:ℚ) (9710676111289,9710676111294) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (29975955/33554432:ℚ) (8363219742882,8363219742895) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (11967085/33554432:ℚ) (1951258410978,1951258411003) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw7,pw70,![pw101,pw102,pw103,pw104]⟩

private def gap11Cap : ℚ := cornerBlendUpper qHi (-29/32:ℚ) (-7/8:ℚ) pw16.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-29/32:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw105 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap12Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-1/4:ℚ) pw105.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw105 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw106 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.1)

private def shift_0001000111 : Fin 3 → ℚ := ![(61015/524288:ℚ), (4514473/16777216:ℚ), (-76243/131072:ℚ)]

private def mixed_0001000111 : ℚ := (7675/65536:ℚ)

private def form_0001000111 : CornerBilinear := cornerBilinearOf 1 shift_0001000111 mixed_0001000111

private theorem check_0001000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001000111) (cross:=mixed_0001000111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001000111) (ps:=profiles) box_0001000111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt18 pt16 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw90,pw20,pw37,pw106] (by decide +kernel) (gx:=gap11Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private theorem check_000100011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100011 :=
  adaptiveCornerCheck_split box_000100011 false check_0001000110 check_0001000111

private theorem check_00010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010001 :=
  adaptiveCornerCheck_split box_00010001 true check_000100010 check_000100011

private theorem check_0001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000 :=
  adaptiveCornerCheck_split box_0001000 false check_00010000 check_00010001

private def box_0001001 : RayRectangle := box_000100.half false true

private def pw107 := cornerPower qLo qHi (5870521/33554432:ℚ) (631055120944,631055120959) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (31036345/33554432:ℚ) (8836953038147,8836953038157) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (27683911/33554432:ℚ) (7372589496228,7372589496246) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (14259129/33554432:ℚ) (2575951966653,2575951966679) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw3,pw70,![pw107,pw108,pw109,pw110]⟩

private def gap13Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw105.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw105 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0001001 : Fin 3 → ℚ := ![(63123/524288:ℚ), (4502929/16777216:ℚ), (-158559/262144:ℚ)]

private def mixed_0001001 : ℚ := (225/2048:ℚ)

private def form_0001001 : CornerBilinear := cornerBilinearOf 1 shift_0001001 mixed_0001001

private theorem check_0001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001001) (cross:=mixed_0001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001001) (ps:=profiles) box_0001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt19 pt12 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw106,pw20,pw37,pw56] (by decide +kernel) (gx:=gap8Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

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

private def box_000101010 : RayRectangle := box_00010101.half false false

private def box_0001010100 : RayRectangle := box_000101010.half true false

private theorem check_0001010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010100 :=
  adaptiveCornerCheck_omitted (r:=box_0001010100) (main:=1) ![⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(899171284973,899171284991),
    (4444444444440,4444444444509),
    (3756064194031,3756064194101)⟩,⟨(2112786109142,2112786109167),
    (6165745954114,6165745954171),
    (5064145854069,5064145854135)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001010101 : RayRectangle := box_000101010.half true true

private theorem check_0001010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010101 :=
  adaptiveCornerCheck_omitted (r:=box_0001010101) (main:=1) ![⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(527515193131,527515193144),
    (3756064194031,3756064194101),
    (2962962962958,2962962963027)⟩,⟨(1582545579396,1582545579418),
    (5634096291049,5634096291111),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000101010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101010 :=
  adaptiveCornerCheck_split box_000101010 true check_0001010100 check_0001010101

private def box_000101011 : RayRectangle := box_00010101.half false true

private def pw111 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw112 := cornerPower qLo qHi (6818927/33554432:ℚ) (800114788943,800114788959) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (31984751/33554432:ℚ) (9268763821951,9268763821958) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (28832657/33554432:ℚ) (7863322477298,7863322477314) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (13110383/33554432:ℚ) (2254873083693,2254873083718) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw111,pw70,![pw112,pw113,pw114,pw115]⟩

private def pw116 := cornerPower qLo qHi (1719095/16777216:ℚ) (270275309159,270275309169) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (16399159/16777216:ℚ) (9645206609985,9645206609990) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (14009545/16777216:ℚ) (7514567492076,7514567492094) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (4864823/16777216:ℚ) (1405530877126,1405530877148) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw111,pw17,![pw116,pw117,pw118,pw119]⟩

private def pw120 := cornerPower qLo qHi (634623/8388608:ℚ) (167101791719,167101791726) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (7974655/8388608:ℚ) (9229234897000,9229234897008) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (6705409/8388608:ℚ) (7011956499293,7011956499312) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (2731775/8388608:ℚ) (1689409715837,1689409715860) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw3,pw17,![pw120,pw121,pw122,pw123]⟩

private def gap14Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-3/4:ℚ) pw18.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw124 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap15Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw124.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw124 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw125 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def pw126 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.1)

private def shift_000101011 : Fin 3 → ℚ := ![(98793/524288:ℚ), (5771799/16777216:ℚ), (-650381/2097152:ℚ)]

private def mixed_000101011 : ℚ := (12177/32768:ℚ)

private def form_000101011 : CornerBilinear := cornerBilinearOf 1 shift_000101011 mixed_000101011

private theorem check_000101011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000101011) (cross:=mixed_000101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000101011) (ps:=profiles) box_000101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt22 pt20 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw20,pw16,pw126] (by decide +kernel) (gx:=gap14Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_00010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010101 :=
  adaptiveCornerCheck_split box_00010101 false check_000101010 check_000101011

private theorem check_0001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010 :=
  adaptiveCornerCheck_split box_0001010 false check_00010100 check_00010101

private def box_0001011 : RayRectangle := box_000101.half true true

private def box_00010110 : RayRectangle := box_0001011.half false false

private def box_000101100 : RayRectangle := box_00010110.half true false

private theorem check_000101100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101100 :=
  adaptiveCornerCheck_omitted (r:=box_000101100) (main:=1) ![⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (2962962962958,2962962963027),
    (1975308641971,1975308642033)⟩,⟨(527515193131,527515193144),
    (4444444444440,4444444444509),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000101101 : RayRectangle := box_00010110.half true true

private theorem check_000101101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101101 :=
  adaptiveCornerCheck_omitted (r:=box_000101101) (main:=1) ![⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(41152263373,41152263377),
    (1975308641971,1975308642033),
    (0,0)⟩,⟨(234754012125,234754012134),
    (3756064194031,3756064194101),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010110 :=
  adaptiveCornerCheck_split box_00010110 true check_000101100 check_000101101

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

private def pw127 := cornerPower qLo qHi (1087925/16777216:ℚ) (130879873048,130879873054) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (13670837/16777216:ℚ) (7228655723062,7228655723081) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (11494987/16777216:ℚ) (5492006854530,5492006854555) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (9476533/16777216:ℚ) (4044060946609,4044060946637) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw45,pw70,![pw127,pw128,pw129,pw130]⟩

private def pw131 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def shift_000110 : Fin 3 → ℚ := ![(1122249/4194304:ℚ), (1588681/4194304:ℚ), (-126837/524288:ℚ)]

private def mixed_000110 : ℚ := (77827/131072:ℚ)

private def form_000110 : CornerBilinear := cornerBilinearOf 1 shift_000110 mixed_000110

private theorem check_000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000110) (cross:=mixed_000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000110) (ps:=profiles) box_000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt20 pt14 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw131,pw37,pw16,pw39] (by decide +kernel) (gx:=gap7Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_000111 : RayRectangle := box_00011.half true true

private def box_0001110 : RayRectangle := box_000111.half false false

private def box_00011100 : RayRectangle := box_0001110.half true false

private def pw132 := cornerPower qLo qHi (499597/4194304:ℚ) (343108217533,343108217544) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (3645325/4194304:ℚ) (8006418707354,8006418707369) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (3170419/4194304:ℚ) (6417391257180,6417391257202) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (2072461/4194304:ℚ) (3271345571505,3271345571532) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw23,pw70,![pw132,pw133,pw134,pw135]⟩

private def pw136 := cornerPower qLo qHi (834615/33554432:ℚ) (28661715771,28661715775) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (30194743/33554432:ℚ) (8460174285752,8460174285765) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (24331209/33554432:ℚ) (6008431352615,6008431352638) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (13417527/33554432:ℚ) (2339172377564,2339172377590) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw23,pw17,![pw136,pw137,pw138,pw139]⟩

private def pw140 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (HlawkaLower.criticalCornerPowers.2.1.1)

private def shift_00011100 : Fin 3 → ℚ := ![(563143/2097152:ℚ), (6779625/16777216:ℚ), (-215669/2097152:ℚ)]

private def mixed_00011100 : ℚ := (42467/65536:ℚ)

private def form_00011100 : CornerBilinear := cornerBilinearOf 1 shift_00011100 mixed_00011100

private theorem check_00011100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011100) (cross:=mixed_00011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011100) (ps:=profiles) box_00011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt23 pt25 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw140,pw19,pw79,pw55] (by decide +kernel) (gx:=gap3Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_00011101 : RayRectangle := box_0001110.half true true

private def box_000111010 : RayRectangle := box_00011101.half true false

private def pw141 := cornerPower qLo qHi (252139/8388608:ℚ) (38690828109,38690828114) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (8116459/8388608:ℚ) (9490696924312,9490696924319) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (6563605/8388608:ℚ) (6778385532302,6778385532323) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (2349291/8388608:ℚ) (1330169812662,1330169812683) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw141,pw142,pw143,pw144]⟩

private def pw145 := cornerPower qLo qHi (15211/2097152:ℚ) (4064591293,4064591296) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (1950869/2097152:ℚ) (8917216738269,8917216738279) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (1457003/2097152:ℚ) (5614451472795,5614451472820) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (771221/2097152:ℚ) (2048383920086,2048383920111) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw23,pw15,![pw145,pw146,pw147,pw148]⟩

private def pw149 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.1)

private def gap16Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw149.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw149 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw150 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (HlawkaLower.criticalCornerPowers.2.1.2.1)

private def shift_000111010 : Fin 3 → ℚ := ![(1297165/2097152:ℚ), (5727957/8388608:ℚ), (1115155/524288:ℚ)]

private def mixed_000111010 : ℚ := (451945/131072:ℚ)

private def form_000111010 : CornerBilinear := cornerBilinearOf 1 shift_000111010 mixed_000111010

private theorem check_000111010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000111010) (cross:=mixed_000111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000111010) (ps:=profiles) box_000111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt27 pt26 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw150,pw19,pw62,pw131] (by decide +kernel) (gx:=gap3Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_000111011 : RayRectangle := box_00011101.half true true

private theorem check_000111011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111011 :=
  adaptiveCornerCheck_omitted (r:=box_000111011) (main:=1) ![⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(41152263373,41152263377),
    (1975308641971,1975308642033),
    (0,0)⟩,⟨(1840611287094,1840611287117),
    (6165745954114,6165745954171),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00011101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011101 :=
  adaptiveCornerCheck_split box_00011101 true check_000111010 check_000111011

private theorem check_0001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001110 :=
  adaptiveCornerCheck_split box_0001110 true check_00011100 check_00011101

private def box_0001111 : RayRectangle := box_000111.half false true

private def pw151 := cornerPower qLo qHi (0:ℚ) (0,0) (HlawkaLower.criticalCornerPowers.1.2.2.1)

private def pw152 := cornerPower qLo qHi (826809/16777216:ℚ) (84714006700,84714006706) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (15950407/16777216:ℚ) (9230241036399,9230241036407) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (11312569/16777216:ℚ) (5354512669570,5354512669596) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (5464647/16777216:ℚ) (1689947380120,1689947380143) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw23,pw151,![pw152,pw153,pw154,pw155]⟩

private def pw156 := cornerPower qLo qHi (3517233/33554432:ℚ) (280189566851,280189566861) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (30037199/33554432:ℚ) (8390318064296,8390318064309) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (20294449/33554432:ℚ) (4507000175843,4507000175870) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (13259983/33554432:ℚ) (2295789921076,2295789921101) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw45,pw151,![pw156,pw157,pw158,pw159]⟩

private def gap17Cap : ℚ := 4*(pw17.cert.values.hi)

private theorem gap17 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_uniform pw17 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0001111 : Fin 3 → ℚ := ![(233537/2097152:ℚ), (5805523/16777216:ℚ), (-1669535/4194304:ℚ)]

private def mixed_0001111 : ℚ := (-42689/524288:ℚ)

private def form_0001111 : CornerBilinear := cornerBilinearOf 1 shift_0001111 mixed_0001111

private theorem check_0001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001111) (cross:=mixed_0001111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001111) (ps:=profiles) box_0001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt29 pt24 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw124,pw19,pw39,pw91] (by decide +kernel) (gx:=gap5Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private theorem check_000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111 :=
  adaptiveCornerCheck_split box_000111 false check_0001110 check_0001111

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

private def box_00100010 : RayRectangle := box_0010001.half false false

private def pw160 := cornerPower qLo qHi (562335/33554432:ℚ) (15328345070,15328345074) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (37186401/33554432:ℚ) (11769110026086,11769110026102) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (29922463/33554432:ℚ) (8339577889483,8339577889497) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw0,pw17,![pw160,pw161,pw162,pw160]⟩

private def pw163 := cornerPower qLo qHi (3592823/33554432:ℚ) (289793464007,289793464017) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (38350217/33554432:ℚ) (12358229324616,12358229324637) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (28758647/33554432:ℚ) (7831355282653,7831355282668) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw0,pw70,![pw163,pw164,pw165,pw163]⟩

private def pw166 := cornerPower qLo qHi (542263/8388608:ℚ) (130232362490,130232362497) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (8894921/8388608:ℚ) (10973388991712,10973388991722) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (6833719/8388608:ℚ) (7225807322859,7225807322878) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (506313/8388608:ℚ) (116815768141,116815768147) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw7,pw17,![pw166,pw167,pw168,pw169]⟩

private def pw170 := cornerPower qLo qHi (5454357/33554432:ℚ) (561635500959,561635500973) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (36488683/33554432:ℚ) (11421043490188,11421043490202) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (26425877/33554432:ℚ) (6848680793386,6848680793406) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (1260053/33554432:ℚ) (55062527151,55062527156) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw7,pw70,![pw170,pw171,pw172,pw173]⟩

private def gap18Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw124.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw124 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw174 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_00100010 : Fin 3 → ℚ := ![(186313/524288:ℚ), (8430169/16777216:ℚ), (-92871/65536:ℚ)]

private def mixed_00100010 : ℚ := (-254817/262144:ℚ)

private def form_00100010 : CornerBilinear := cornerBilinearOf 1 shift_00100010 mixed_00100010

private theorem check_00100010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100010) (cross:=mixed_00100010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100010) (ps:=profiles) box_00100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt32 pt33 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw140,pw174,pw71,pw124] (by decide +kernel) (gx:=gap0Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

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

private def pw175 := cornerPower qLo qHi (5230655/16777216:ℚ) (1576700939095,1576700939118) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (19935169/16777216:ℚ) (13143581795466,13143581795494) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (13619263/16777216:ℚ) (7185480705106,7185480705125) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw0,pw45,![pw175,pw176,pw177,pw175]⟩

private def pw178 := cornerPower qLo qHi (1848023/8388608:ℚ) (909300288980,909300288998) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (8637737/8388608:ℚ) (10474782027180,10474782027186) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (6042327/8388608:ℚ) (5945187383886,5945187383910) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (249129/8388608:ℚ) (37961316972,37961316977) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw3,pw70,![pw178,pw179,pw180,pw181]⟩

private def pw182 := cornerPower qLo qHi (14557435/33554432:ℚ) (2661886440681,2661886440708) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (35774213/33554432:ℚ) (11068632512984,11068632512994) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (22946043/33554432:ℚ) (5475382690558,5475382690583) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (6168827/33554432:ℚ) (682629591934,682629591950) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw3,pw45,![pw182,pw183,pw184,pw185]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw105.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw105 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw186 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (HlawkaLower.criticalCornerPowers.2.1.2.2.1)

private def shift_001001 : Fin 3 → ℚ := ![(691891/4194304:ℚ), (1510807/4194304:ℚ), (-3861607/4194304:ℚ)]

private def mixed_001001 : ℚ := (-37107/131072:ℚ)

private def form_001001 : CornerBilinear := cornerBilinearOf 1 shift_001001 mixed_001001

private theorem check_001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001001) (cross:=mixed_001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001001) (ps:=profiles) box_001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt35 pt36 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw126,pw80,pw16,pw186] (by decide +kernel) (gx:=gap1Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private theorem check_00100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100 :=
  adaptiveCornerCheck_split box_00100 true check_001000 check_001001

private def box_00101 : RayRectangle := box_0010.half false true

private def box_001010 : RayRectangle := box_00101.half true false

private def box_0010100 : RayRectangle := box_001010.half true false

private def box_00101000 : RayRectangle := box_0010100.half false false

private theorem check_00101000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00101000 :=
  adaptiveCornerCheck_omitted (r:=box_00101000) (main:=1) ![⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(123456790122,123456790128),
    (0,0),
    (2962962962958,2962962963027)⟩,⟨(1111111111109,1111111111128),
    (5634096291049,5634096291111),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00101001 : RayRectangle := box_0010100.half false true

private def box_001010010 : RayRectangle := box_00101001.half true false

private theorem check_001010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001010010 :=
  adaptiveCornerCheck_omitted (r:=box_001010010) (main:=1) ![⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(41152263373,41152263377),
    (0,0),
    (1975308641971,1975308642033)⟩,⟨(2398568731244,2398568731270),
    (6666666666663,6666666666715),
    (5064145854069,5064145854135)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001010011 : RayRectangle := box_00101001.half true true

private theorem check_001010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001010011 :=
  adaptiveCornerCheck_omitted (r:=box_001010011) (main:=1) ![⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(1840611287094,1840611287117),
    (6165745954114,6165745954171),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00101001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00101001 :=
  adaptiveCornerCheck_split box_00101001 true check_001010010 check_001010011

private theorem check_0010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010100 :=
  adaptiveCornerCheck_split box_0010100 false check_00101000 check_00101001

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

private def pw187 := cornerPower qLo qHi (25072671/33554432:ℚ) (6301212435595,6301212435617) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (42036193/33554432:ℚ) (14293079348239,14293079348276) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw187,pw188,pw187,pw187]⟩

private def pw189 := cornerPower qLo qHi (14771183/16777216:ℚ) (8172299144628,8172299144642) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (18783249/16777216:ℚ) (11960345078786,11960345078803) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (10576879/16777216:ℚ) (4813191853788,4813191853814) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw189,pw190,pw191,pw191]⟩

private def gap20Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw55.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw55 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw192 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.1)

private def shift_00110 : Fin 3 → ℚ := ![(471749/4194304:ℚ), (6037047/16777216:ℚ), (-7717033/8388608:ℚ)]

private def mixed_00110 : ℚ := (-186785/1048576:ℚ)

private def form_00110 : CornerBilinear := cornerBilinearOf 1 shift_00110 mixed_00110

private theorem check_00110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110) (cross:=mixed_00110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110) (ps:=profiles) box_00110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt38 pt37 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw71,pw192,pw62,pw18] (by decide +kernel) (gx:=gap1Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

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

private def pw193 := cornerPower qLo qHi (19248571/33554432:ℚ) (4144451715032,4144451715060) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (22694469/33554432:ℚ) (5380542064424,5380542064450) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (44414395/33554432:ℚ) (15595776406377,15595776406426) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw70,pw0,![pw193,pw193,pw194,pw195]⟩

private def pw196 := cornerPower qLo qHi (4770885/33554432:ℚ) (454252705150,454252705163) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (21548101/33554432:ℚ) (4956178089564,4956178089590) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (20394939/33554432:ℚ) (4542422759184,4542422759211) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (29936709/33554432:ℚ) (8345871779206,8345871779219) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw70,pw45,![pw196,pw197,pw198,pw199]⟩

private def pw200 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def shift_01000 : Fin 3 → ℚ := ![(214829/2097152:ℚ), (3305769/16777216:ℚ), (-5994527/8388608:ℚ)]

private def mixed_01000 : ℚ := (94551/2097152:ℚ)

private def form_01000 : CornerBilinear := cornerBilinearOf 1 shift_01000 mixed_01000

private theorem check_01000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01000) (cross:=mixed_01000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01000) (ps:=profiles) box_01000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt14 pt40 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw61,pw39,pw62,pw200] (by decide +kernel) (gx:=gap13Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_01001 : RayRectangle := box_0100.half true true

private def pw201 := cornerPower qLo qHi (7581697/33554432:ℚ) (946543173685,946543173703) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (25972735/33554432:ℚ) (6663480371580,6663480371602) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (15970305/33554432:ℚ) (3082832660292,3082832660320) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (17584127/33554432:ℚ) (3590983683632,3590983683660) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw70,pw151,![pw201,pw202,pw203,pw204]⟩

private def gap21Cap : ℚ := 4*(pw70.cert.values.hi)

private theorem gap21 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_uniform pw70 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw205 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def shift_01001 : Fin 3 → ℚ := ![(8115/262144:ℚ), (5131055/16777216:ℚ), (-4169241/8388608:ℚ)]

private def mixed_01001 : ℚ := (-205267/2097152:ℚ)

private def form_01001 : CornerBilinear := cornerBilinearOf 1 shift_01001 mixed_01001

private theorem check_01001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01001) (cross:=mixed_01001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01001) (ps:=profiles) box_01001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt30 pt41 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw205,pw71,pw18,pw71] (by decide +kernel) (gx:=gap13Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_0100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0100 :=
  adaptiveCornerCheck_split box_0100 true check_01000 check_01001

private def box_0101 : RayRectangle := box_010.half false true

private def pw206 := cornerPower qLo qHi (3826777/8388608:ℚ) (2882403926556,2882403926583) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (4561831/8388608:ℚ) (3808000950066,3808000950094) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (12215385/8388608:ℚ) (18142337226913,18142337226989) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw151,pw0,![pw206,pw206,pw207,pw208]⟩

private def pw209 := cornerPower qLo qHi (12245421/33554432:ℚ) (2023676952881,2023676952905) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (21309011/33554432:ℚ) (4869301166327,4869301166354) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw151,pw151,![pw209,pw210,pw209,pw210]⟩

private def gap22Cap : ℚ := 4*(pw45.cert.values.hi)

private theorem gap22 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_uniform pw45 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw211 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.1)

private def pw212 := cornerPower (2-qHi) (2-qLo) (32/47:ℚ) (8525313722457,8525313722495) (by decide +kernel)

private def shift_0101 : Fin 3 → ℚ := ![(-117355/1048576:ℚ), (4531795/16777216:ℚ), (-10775313/16777216:ℚ)]

private def mixed_0101 : ℚ := (-722261/4194304:ℚ)

private def form_0101 : CornerBilinear := cornerBilinearOf 1 shift_0101 mixed_0101

private theorem check_0101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101) (cross:=mixed_0101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101) (ps:=profiles) box_0101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt42 pt43 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw91,pw39,pw211,pw212] (by decide +kernel) (gx:=gap17Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private theorem check_010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_split box_010 false check_0100 check_0101

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def box_011000 : RayRectangle := box_01100.half true false

private def pw213 := cornerPower qLo qHi (10538911/33554432:ℚ) (1595278548403,1595278548426) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (31404129/33554432:ℚ) (9003502787775,9003502787784) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (18927519/33554432:ℚ) (4035424684084,4035424684112) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (6238305/33554432:ℚ) (694855324311,694855324326) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw45,pw70,![pw213,pw214,pw215,pw216]⟩

private def pw217 := cornerPower qLo qHi (14908305/33554432:ℚ) (2764288965969,2764288965996) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (27034735/33554432:ℚ) (7100460169401,7100460169420) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (10257519/33554432:ℚ) (1528297195492,1528297195514) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw70,pw70,![pw217,pw218,pw217,pw219]⟩

private def gap23Cap : ℚ := 4*(pw17.cert.values.hi)

private theorem gap23 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_uniform pw17 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw220 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_011000 : Fin 3 → ℚ := ![(8115/262144:ℚ), (5131055/16777216:ℚ), (-1718617/2097152:ℚ)]

private def mixed_011000 : ℚ := (-152465/524288:ℚ)

private def form_011000 : CornerBilinear := cornerBilinearOf 1 shift_011000 mixed_011000

private theorem check_011000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011000) (cross:=mixed_011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011000) (ps:=profiles) box_011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt45 pt42 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw106,pw37,pw38,pw220] (by decide +kernel) (gx:=gap13Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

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

private def pw221 := cornerPower qLo qHi (11214219/16777216:ℚ) (5280918230138,5280918230163) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (13951605/16777216:ℚ) (7465369034621,7465369034639) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (7019915/16777216:ℚ) (2513443586672,2513443586699) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (1368693/16777216:ℚ) (188323649957,188323649965) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw70,pw45,![pw221,pw222,pw223,pw224]⟩

private def pw225 := cornerPower qLo qHi (13562873/16777216:ℚ) (7138383324613,7138383324632) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (11602951/16777216:ℚ) (5573987324126,5573987324151) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (5174265/16777216:ℚ) (1549844976565,1549844976588) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (3214343/16777216:ℚ) (728764218606,728764218622) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw151,pw45,![pw225,pw226,pw227,pw228]⟩

private def gap24Cap : ℚ := 4*(pw70.cert.values.hi)

private theorem gap24 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_uniform pw70 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01110 : Fin 3 → ℚ := ![(-117355/1048576:ℚ), (4531795/16777216:ℚ), (-6491717/8388608:ℚ)]

private def mixed_01110 : ℚ := (-2099/131072:ℚ)

private def form_01110 : CornerBilinear := cornerBilinearOf 1 shift_01110 mixed_01110

private theorem check_01110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01110) (cross:=mixed_01110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01110) (ps:=profiles) box_01110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt47 pt44 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw79,pw55,pw56] (by decide +kernel) (gx:=gap17Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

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

private def pw229 := cornerPower qLo qHi (1333703/1048576:ℚ) (14640770680147,14640770680188) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (763449/1048576:ℚ) (6047288025590,6047288025613) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (285127/1048576:ℚ) (1269422295634,1269422295654) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw151,pw0,![pw229,pw230,pw231,pw231]⟩

private def pw232 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw233 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pt50 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw232,pw232,pw232,pw233]⟩

private def pw234 := cornerPower qLo qHi (65507159/33554432:ℚ) (28873086969316,28873086969525) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (1601705/33554432:ℚ) (80537709996,80537710002) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw234,pw235,pw235,pw235]⟩

private def gap25Cap : ℚ := 4*(pw45.cert.values.hi)

private theorem gap25 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_uniform pw45 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap26Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap26 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw236 := cornerPower (2-qHi) (2-qLo) (32/63:ℚ) (7549181744902,7549181744960) (by decide +kernel)

private def pw237 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.1)

private def pw238 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_1 : Fin 3 → ℚ := ![(-287959/2097152:ℚ), (1545761/8388608:ℚ), (-6107793/8388608:ℚ)]

private def mixed_1 : ℚ := (-3747775/16777216:ℚ)

private def form_1 : CornerBilinear := cornerBilinearOf 1 shift_1 mixed_1

private theorem check_1 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1) (cross:=mixed_1)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1) (ps:=profiles) box_1 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt49 pt50 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw236,pw18,pw237,pw238] (by decide +kernel) (gx:=gap25Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private theorem check_root : AdaptiveCornerCheck 1 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 6 → Fin 4 → ℚ := ![![(811/7920:ℚ), (17/40:ℚ), (3743/7920:ℚ), (0:ℚ)], ![(811/8000:ℚ), (1683/4000:ℚ), (3743/8000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(289/3168:ℚ), (17/40:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(289/3200:ℚ), (1683/4000:ℚ), (7663/16000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(3743/7920:ℚ), (17/40:ℚ), (811/7920:ℚ)], ![(971846817/2097152000:ℚ), (3571556151/8388608000:ℚ), (929664581/8388608000:ℚ)], ![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)], ![(995046561/2097152000:ℚ), (347875717/838860800:ℚ), (464832293/4194304000:ℚ)], ![(7663/15840:ℚ), (17/40:ℚ), (289/3168:ℚ)], ![(995046561/2097152000:ℚ), (1785778073/4194304000:ℚ), (83686561/838860800:ℚ)]]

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


end HlawkaExplicitHighZeroBox1001100Ray1
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    (let z : Fin 3 → ℝ := ![x, 1, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 6 → Fin 4 → ℚ := ![![(247/1980:ℚ), (1063/2640:ℚ), (3743/7920:ℚ), (0:ℚ)], ![(247/2000:ℚ), (3189/8000:ℚ), (3743/8000:ℚ), (1/100:ℚ)], ![(247/1980:ℚ), (689/1760:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(247/2000:ℚ), (6201/16000:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)]]
      let A : Fin 6 → Fin 3 → ℚ := ![![(3743/7920:ℚ), (1063/2640:ℚ), (247/1980:ℚ)], ![(3889314563/8388608000:ℚ), (423253603/1048576000:ℚ), (1113264613/8388608000:ℚ)], ![(7663/15840:ℚ), (689/1760:ℚ), (247/1980:ℚ)], ![(3963626419/8388608000:ℚ), (3311335473/8388608000:ℚ), (278411527/2097152000:ℚ)], ![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)], ![(497218793/1048576000:ℚ), (211823579/524288000:ℚ), (127710049/1048576000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 6,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) ∧
    (let z : Fin 3 → ℝ := ![x, 1, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 10 → Fin 4 → ℚ := ![![(367/3960:ℚ), (3593/7920:ℚ), (3593/7920:ℚ), (0:ℚ)], ![(367/4000:ℚ), (3593/8000:ℚ), (3593/8000:ℚ), (1/100:ℚ)], ![(367/3960:ℚ), (1181/2640:ℚ), (3643/7920:ℚ), (0:ℚ)], ![(367/4000:ℚ), (3543/8000:ℚ), (3643/8000:ℚ), (1/100:ℚ)], ![(607/7920:ℚ), (7313/15840:ℚ), (7313/15840:ℚ), (0:ℚ)], ![(607/8000:ℚ), (7313/16000:ℚ), (7313/16000:ℚ), (1/100:ℚ)], ![(59/660:ℚ), (1181/2640:ℚ), (1223/2640:ℚ), (0:ℚ)], ![(177/2000:ℚ), (3543/8000:ℚ), (3669/8000:ℚ), (1/100:ℚ)], ![(607/7920:ℚ), (911/1980:ℚ), (1223/2640:ℚ), (0:ℚ)], ![(607/8000:ℚ), (911/2000:ℚ), (3669/8000:ℚ), (1/100:ℚ)]]
      let A : Fin 10 → Fin 3 → ℚ := ![![(3593/7920:ℚ), (3593/7920:ℚ), (367/3960:ℚ)], ![(3760388803/8388608000:ℚ), (3776740193/8388608000:ℚ), (212869751/2097152000:ℚ)], ![(3643/7920:ℚ), (1181/2640:ℚ), (367/3960:ℚ)], ![(3810649263/8388608000:ℚ), (1863238109/4194304000:ℚ), (851482519/8388608000:ℚ)], ![(7313/15840:ℚ), (7313/15840:ℚ), (607/7920:ℚ)], ![(3825510609/8388608000:ℚ), (3844615349/8388608000:ℚ), (359241021/4194304000:ℚ)], ![(1223/2640:ℚ), (1181/2640:ℚ), (59/660:ℚ)], ![(3837909879/8388608000:ℚ), (3726473823/8388608000:ℚ), (412112149/4194304000:ℚ)], ![(1223/2640:ℚ), (911/1980:ℚ), (607/7920:ℚ)], ![(3838635829/8388608000:ℚ), (3831488159/8388608000:ℚ), (179621003/2097152000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 10,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) ∧
    (let z : Fin 3 → ℝ := ![x, 1, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 6 → Fin 4 → ℚ := ![![(811/7920:ℚ), (17/40:ℚ), (3743/7920:ℚ), (0:ℚ)], ![(811/8000:ℚ), (1683/4000:ℚ), (3743/8000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(289/3168:ℚ), (17/40:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(289/3200:ℚ), (1683/4000:ℚ), (7663/16000:ℚ), (1/100:ℚ)]]
      let A : Fin 6 → Fin 3 → ℚ := ![![(3743/7920:ℚ), (17/40:ℚ), (811/7920:ℚ)], ![(971846817/2097152000:ℚ), (3571556151/8388608000:ℚ), (929664581/8388608000:ℚ)], ![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)], ![(995046561/2097152000:ℚ), (347875717/838860800:ℚ), (464832293/4194304000:ℚ)], ![(7663/15840:ℚ), (17/40:ℚ), (289/3168:ℚ)], ![(995046561/2097152000:ℚ), (1785778073/4194304000:ℚ), (83686561/838860800:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 6,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) := by
  intro x y hx hy
  refine ⟨?_,?_,?_⟩
  · obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox100100Ray1.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj
  · obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox10101010Ray1.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj
  · obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox1001100Ray1.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj

#print axioms solution

