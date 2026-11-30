-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p13
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:35:30.775701+00:00
-- url     : https://prove2.me/submissions/8b176193-8438-4fdf-9050-e945dfb330a9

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

namespace HlawkaExplicitHighZeroBox10101011Ray1

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(59/660:ℚ), (1181/2640:ℚ), (1223/2640:ℚ), (0:ℚ)],![(1223/2640:ℚ), (1181/2640:ℚ), (59/660:ℚ)]⟩,
  ⟨![(177/2000:ℚ), (3543/8000:ℚ), (3669/8000:ℚ), (1/100:ℚ)],![(959314121/2097152000:ℚ), (1863544699/4194304000:ℚ), (412131059/4194304000:ℚ)]⟩,
  ⟨![(607/7920:ℚ), (911/1980:ℚ), (1223/2640:ℚ), (0:ℚ)],![(1223/2640:ℚ), (911/1980:ℚ), (607/7920:ℚ)]⟩,
  ⟨![(607/8000:ℚ), (911/2000:ℚ), (3669/8000:ℚ), (1/100:ℚ)],![(959179381/2097152000:ℚ), (3833441279/8388608000:ℚ), (718449197/8388608000:ℚ)]⟩,
  ⟨![(79/990:ℚ), (1181/2640:ℚ), (749/1584:ℚ), (0:ℚ)],![(749/1584:ℚ), (1181/2640:ℚ), (79/990:ℚ)]⟩,
  ⟨![(79/1000:ℚ), (3543/8000:ℚ), (749/1600:ℚ), (1/100:ℚ)],![(195780809/419430400:ℚ), (3728410983/8388608000:ℚ), (744580837/8388608000:ℚ)]⟩,
  ⟨![(607/7920:ℚ), (223/495:ℚ), (749/1584:ℚ), (0:ℚ)],![(749/1584:ℚ), (223/495:ℚ), (607/7920:ℚ)]⟩,
  ⟨![(607/8000:ℚ), (223/500:ℚ), (749/1600:ℚ), (1/100:ℚ)],![(78339883/167772160:ℚ), (3753153393/8388608000:ℚ), (718460457/8388608000:ℚ)]⟩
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

private def pw1 := cornerPower qLo qHi (30445971/33554432:ℚ) (8572012281354,8572012281365) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (36662893/33554432:ℚ) (11507589151304,11507589151318) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw2,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (HlawkaLower.criticalCornerPowers.1.1)

private def pw4 := cornerPower qLo qHi (7616471/16777216:ℚ) (2860300009587,2860300009614) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (16005079/16777216:ℚ) (9280436005237,9280436005244) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (17549353/16777216:ℚ) (10739203972795,10739203972803) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (348057/524288:ℚ) (5224012325567,5224012325592) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (438375/524288:ℚ) (7530263176804,7530263176822) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (610201/524288:ℚ) (12719023788482,12719023788505) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw7,pw8,pw9]⟩

private def pw10 := cornerPower qLo qHi (3655191/16777216:ℚ) (893421197308,893421197325) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (12043799/16777216:ℚ) (5913362583471,5913362583495) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (13122025/16777216:ℚ) (6774142548161,6774142548182) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw12,pw11]⟩

private def pw13 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (HlawkaLower.criticalCornerPowers.1.2.2.2.1)

private def pw14 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.1)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.1)

private def pw16 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.1)

private def pw17 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw18 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.1)

private def shift_0000 : Fin 3 → ℚ := ![(713811/8388608:ℚ), (1447535/16777216:ℚ), (-6328895/8388608:ℚ)]

private def mixed_0000 : ℚ := (247763/4194304:ℚ)

private def form_0000 : CornerBilinear := cornerBilinearOf 1 shift_0000 mixed_0000

private theorem check_0000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000) (cross:=mixed_0000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000) (ps:=profiles) box_0000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw16,pw17,pw18] (by decide +kernel) (gx:=gap0Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_0001 : RayRectangle := box_000.half true true

private def box_00010 : RayRectangle := box_0001.half false false

private def box_000100 : RayRectangle := box_00010.half true false

private def pw19 := cornerPower qLo qHi (3925793/16777216:ℚ) (1000501035231,1000501035250) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (16508705/16777216:ℚ) (9747524688625,9747524688629) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (17045727/16777216:ℚ) (10254850164929,10254850164933) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw19,pw20,pw21,pw19]⟩

private def pw22 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw23 := cornerPower qLo qHi (5539741/16777216:ℚ) (1726902450516,1726902450539) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (13928349/16777216:ℚ) (7445655282859,7445655282877) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (15431779/16777216:ℚ) (8759103912243,8759103912253) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (9734045/16777216:ℚ) (4219614635018,4219614635045) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw22,pw3,![pw23,pw24,pw25,pw26]⟩

private def pw27 := cornerPower qLo qHi (3914899/33554432:ℚ) (332034721344,332034721354) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (29080723/33554432:ℚ) (7970819850260,7970819850275) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (29639533/33554432:ℚ) (8214942774411,8214942774425) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (12303507/33554432:ℚ) (2038912555862,2038912555886) (by decide +kernel)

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

private def shift_000100 : Fin 3 → ℚ := ![(237195/2097152:ℚ), (1183895/8388608:ℚ), (-289995/524288:ℚ)]

private def mixed_000100 : ℚ := (216773/1048576:ℚ)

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

private def pw38 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw39 := cornerPower qLo qHi (6054455/33554432:ℚ) (662679097725,662679097740) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (33317431/33554432:ℚ) (9888282737986,9888282737990) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (33791433/33554432:ℚ) (10112179801324,10112179801328) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw0,pw38,![pw39,pw40,pw41,pw39]⟩

private def pw42 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw43 := cornerPower qLo qHi (3464579/16777216:ℚ) (820711742755,820711742772) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (16047491/16777216:ℚ) (9319444091851,9319444091858) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (16458365/16777216:ℚ) (9700456674865,9700456674870) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (4513155/16777216:ℚ) (1247933788126,1247933788146) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw42,pw13,![pw43,pw44,pw45,pw46]⟩

private def pw47 := cornerPower qLo qHi (5144043/33554432:ℚ) (511840607871,511840607884) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (32407019/33554432:ℚ) (9463459682020,9463459682026) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (32604693/33554432:ℚ) (9555113984901,9555113984906) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (7241195/33554432:ℚ) (880056650111,880056650128) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw42,pw38,![pw47,pw48,pw49,pw50]⟩

private def pw51 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.1)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-15/16:ℚ) pw15.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw15 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw52 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (HlawkaLower.criticalCornerPowers.2.1.1)

private def gap4Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-3/16:ℚ) pw52.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-3/16:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw52 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw53 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.1)

private def pw54 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def shift_0001010000 : Fin 3 → ℚ := ![(43553/262144:ℚ), (1725227/8388608:ℚ), (-556299/1048576:ℚ)]

private def mixed_0001010000 : ℚ := (751/4096:ℚ)

private def form_0001010000 : CornerBilinear := cornerBilinearOf 1 shift_0001010000 mixed_0001010000

private theorem check_0001010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001010000) (cross:=mixed_0001010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001010000) (ps:=profiles) box_0001010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt7 pt8 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw33,pw35,pw53,pw54] (by decide +kernel) (gx:=gap3Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_0001010001 : RayRectangle := box_000101000.half true true

private def box_00010100010 : RayRectangle := box_0001010001.half false false

private theorem check_00010100010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010100010 :=
  adaptiveCornerCheck_omitted (r:=box_00010100010) (main:=1) ![⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(527515193131,527515193144),
    (3756064194031,3756064194101),
    (2962962962958,2962962963027)⟩,⟨(613537095697,613537095711),
    (4110497302741,4110497302810),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010100011 : RayRectangle := box_0001010001.half false true

private def pw55 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (5598485/33554432:ℚ) (585338859125,585338859139) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (32861461/33554432:ℚ) (9674654119838,9674654119843) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (33198827/33554432:ℚ) (9832549399445,9832549399449) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (6647061/33554432:ℚ) (768388411225,768388411241) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw55,pw38,![pw56,pw57,pw58,pw59]⟩

private def pw60 := cornerPower qLo qHi (3843685/33554432:ℚ) (322512798782,322512798793) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (33203813/33554432:ℚ) (9834890034687,9834890034691) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (32856475/33554432:ℚ) (9672327633153,9672327633158) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (4892261/33554432:ℚ) (472705358477,472705358490) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw55,pw31,![pw60,pw61,pw62,pw63]⟩

private def pw64 := cornerPower qLo qHi (3399551/33554432:ℚ) (265476988412,265476988421) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (32759679/33554432:ℚ) (9627203184765,9627203184771) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (32252033/33554432:ℚ) (9391826540130,9391826540137) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (5496703/33554432:ℚ) (568562200873,568562200886) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw42,pw31,![pw64,pw65,pw66,pw67]⟩

private def pw68 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.1)

private def gap5Cap : ℚ := cornerBlendUpper qHi (-31/32:ℚ) (-15/16:ℚ) pw15.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-31/32:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw15 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw69 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap6Cap : ℚ := cornerBlendUpper qHi (-3/16:ℚ) (-1/8:ℚ) pw69.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((-3/16:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw69 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw70 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_00010100011 : Fin 3 → ℚ := ![(50385/262144:ℚ), (3982243/16777216:ℚ), (-96669/262144:ℚ)]

private def mixed_00010100011 : ℚ := (2577/8192:ℚ)

private def form_00010100011 : CornerBilinear := cornerBilinearOf 1 shift_00010100011 mixed_00010100011

private theorem check_00010100011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010100011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010100011) (cross:=mixed_00010100011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010100011) (ps:=profiles) box_00010100011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt11 pt9 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw52,pw35,pw35,pw70] (by decide +kernel) (gx:=gap5Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_0001010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010001 :=
  adaptiveCornerCheck_split box_0001010001 false check_00010100010 check_00010100011

private theorem check_000101000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101000 :=
  adaptiveCornerCheck_split box_000101000 true check_0001010000 check_0001010001

private def box_000101001 : RayRectangle := box_00010100.half false true

private def pw71 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.1)

private def pw72 := cornerPower qLo qHi (3005435/16777216:ℚ) (655133946260,655133946275) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (15588347/16777216:ℚ) (8900374166034,8900374166044) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (15868933/16777216:ℚ) (9155625454540,9155625454548) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (5102587/16777216:ℚ) (1515954485377,1515954485399) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw71,pw13,![pw72,pw73,pw74,pw75]⟩

private def pw76 := cornerPower qLo qHi (2522015/33554432:ℚ) (165385953153,165385953160) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (31882143/33554432:ℚ) (9221680056230,9221680056238) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (31032417/33554432:ℚ) (8835180456003,8835180456014) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (6716319/33554432:ℚ) (781116396608,781116396624) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw71,pw31,![pw76,pw77,pw78,pw79]⟩

private def pw80 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap7Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-7/8:ℚ) pw80.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw80 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw81 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.1)

private def gap8Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw69.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw69 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw82 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (HlawkaLower.criticalCornerPowers.2.1.2.2.1)

private def shift_000101001 : Fin 3 → ℚ := ![(13237/65536:ℚ), (511925/2097152:ℚ), (-821175/2097152:ℚ)]

private def mixed_000101001 : ℚ := (2547/8192:ℚ)

private def form_000101001 : CornerBilinear := cornerBilinearOf 1 shift_000101001 mixed_000101001

private theorem check_000101001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000101001) (cross:=mixed_000101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000101001) (ps:=profiles) box_000101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt12 pt13 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw35,pw35,pw82] (by decide +kernel) (gx:=gap7Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_00010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010100 :=
  adaptiveCornerCheck_split box_00010100 false check_000101000 check_000101001

private def box_00010101 : RayRectangle := box_0001010.half false true

private def pw83 := cornerPower qLo qHi (647189/33554432:ℚ) (19152922838,19152922842) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (30007317/33554432:ℚ) (8377092285851,8377092285864) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (28712939/33554432:ℚ) (7811636608530,7811636608546) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (9035797/33554432:ℚ) (1250013305996,1250013306017) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw22,pw31,![pw83,pw84,pw85,pw86]⟩

private def gap9Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw32.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw87 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_00010101 : Fin 3 → ℚ := ![(443471/2097152:ℚ), (4234609/16777216:ℚ), (19539/262144:ℚ)]

private def mixed_00010101 : ℚ := (221145/262144:ℚ)

private def form_00010101 : CornerBilinear := cornerBilinearOf 1 shift_00010101 mixed_00010101

private theorem check_00010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010101) (cross:=mixed_00010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010101) (ps:=profiles) box_00010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt14 pt6 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw52,pw16,pw16,pw87] (by decide +kernel) (gx:=gap9Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_0001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010 :=
  adaptiveCornerCheck_split box_0001010 false check_00010100 check_00010101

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

private def box_000101100010 : RayRectangle := box_00010110001.half true false

private def pw88 := cornerPower qLo qHi (3/32:ℚ) (234754012125,234754012134) (HlawkaLower.criticalCornerPowers.2.2.2.1.1)

private def pw89 := cornerPower qLo qHi (2986111/33554432:ℚ) (216156722510,216156722519) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (33394815/33554432:ℚ) (9924708979897,9924708979901) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (32665473/33554432:ℚ) (9583360970491,9583360970497) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (4034687/33554432:ℚ) (348280796936,348280796947) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw55,pw88,![pw89,pw90,pw91,pw92]⟩

private def pw93 := cornerPower qLo qHi (2550079/33554432:ℚ) (168312318364,168312318372) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (32958783/33554432:ℚ) (9720106273777,9720106273782) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (32052929/33554432:ℚ) (9300097594447,9300097594455) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (4647231/33554432:ℚ) (435734071223,435734071236) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw42,pw88,![pw93,pw94,pw95,pw96]⟩

private def pw97 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (HlawkaLower.criticalCornerPowers.2.1.2.1)

private def gap10Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-3/32:ℚ) pw97.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-3/32:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw97 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000101100010 : Fin 3 → ℚ := ![(56281/262144:ℚ), (4427099/16777216:ℚ), (-20531/131072:ℚ)]

private def mixed_000101100010 : ℚ := (4051/8192:ℚ)

private def form_000101100010 : CornerBilinear := cornerBilinearOf 1 shift_000101100010 mixed_000101100010

private theorem check_000101100010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101100010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000101100010) (cross:=mixed_000101100010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000101100010) (ps:=profiles) box_000101100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt16 pt12 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw69,pw35,pw35,pw52] (by decide +kernel) (gx:=gap5Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_000101100011 : RayRectangle := box_00010110001.half true true

private theorem check_000101100011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101100011 :=
  adaptiveCornerCheck_omitted (r:=box_000101100011) (main:=1) ![⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(175838397709,175838397717),
    (2504042796019,2504042796085),
    (1975308641971,1975308642033)⟩,⟨(370370370368,370370370380),
    (3376097236044,3376097236114),
    (2504042796019,2504042796085)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00010110001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010110001 :=
  adaptiveCornerCheck_split box_00010110001 true check_000101100010 check_000101100011

private theorem check_0001011000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011000 :=
  adaptiveCornerCheck_split box_0001011000 false check_00010110000 check_00010110001

private def box_0001011001 : RayRectangle := box_000101100.half false true

private def pw98 := cornerPower qLo qHi (1723971/33554432:ℚ) (90497117616,90497117621) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (33181251/33554432:ℚ) (9824300135967,9824300135971) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (31830461/33554432:ℚ) (9197998248828,9197998248836) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (3821123/33554432:ℚ) (319517439704,319517439714) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw42,pw81,![pw98,pw99,pw100,pw101]⟩

private def pw102 := cornerPower qLo qHi (905137/33554432:ℚ) (32593984444,32593984448) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (32362417/33554432:ℚ) (9442824453334,9442824453340) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (30552143/33554432:ℚ) (8619439151396,8619439151407) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (5099441/33554432:ℚ) (504824449579,504824449593) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw71,pw81,![pw102,pw103,pw104,pw105]⟩

private def pw106 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.1)

private def gap11Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw106.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw106 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0001011001 : Fin 3 → ℚ := ![(72111/262144:ℚ), (5423627/16777216:ℚ), (126763/524288:ℚ)]

private def mixed_0001011001 : ℚ := (29351/32768:ℚ)

private def form_0001011001 : CornerBilinear := cornerBilinearOf 1 shift_0001011001 mixed_0001011001

private theorem check_0001011001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001011001) (cross:=mixed_0001011001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001011001) (ps:=profiles) box_0001011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt18 pt14 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw69,pw35,pw16,pw70] (by decide +kernel) (gx:=gap7Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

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

private def pw107 := cornerPower qLo qHi (233827/8388608:ℚ) (34332690952,34332690956) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (8360291/8388608:ℚ) (9946550070775,9946550070778) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (7892637/8388608:ℚ) (9079241648246,9079241648255) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (758115/8388608:ℚ) (221498491428,221498491437) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw42,pw51,![pw107,pw108,pw109,pw110]⟩

private def pw111 := cornerPower qLo qHi (199715/33554432:ℚ) (2971124191,2971124194) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (32705571/33554432:ℚ) (9602013016122,9602013016128) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (30208989/33554432:ℚ) (8466501606141,8466501606154) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (4394019/33554432:ℚ) (398708678939,398708678951) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw71,pw51,![pw111,pw112,pw113,pw114]⟩

private def pw115 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.1)

private def gap12Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw115.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw115 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw116 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (HlawkaLower.criticalCornerPowers.2.2.1.2.1)

private def shift_00010110110 : Fin 3 → ℚ := ![(6191/16384:ℚ), (7138581/16777216:ℚ), (61515/32768:ℚ)]

private def mixed_00010110110 : ℚ := (83241/32768:ℚ)

private def form_00010110110 : CornerBilinear := cornerBilinearOf 1 shift_00010110110 mixed_00010110110

private theorem check_00010110110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010110110) (cross:=mixed_00010110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010110110) (ps:=profiles) box_00010110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt20 pt19 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw106,pw35,pw16,pw116] (by decide +kernel) (gx:=gap7Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_00010110111 : RayRectangle := box_0001011011.half true true

private def box_000101101110 : RayRectangle := box_00010110111.half false false

private theorem check_000101101110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101101110 :=
  adaptiveCornerCheck_omitted (r:=box_000101101110) (main:=1) ![⟨(8790356821163,8790356821174),
    (9629511313651,9629511313660),
    (9440428223900,9440428223913)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(13717421123,13717421127),
    (1316872427980,1316872428031),
    (0,0)⟩,⟨(234754012125,234754012134),
    (2962962962958,2962962963027),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000101101111 : RayRectangle := box_00010110111.half false true

private def box_0001011011110 : RayRectangle := box_000101101111.half true false

private def pw117 := cornerPower qLo qHi (29/32:ℚ) (8555388077909,8555388077921) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (137585/8388608:ℚ) (14813361572,14813361576) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (8264049/8388608:ℚ) (9765679614980,9765679614985) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (7726735/8388608:ℚ) (8778625751039,8778625751050) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (924017/8388608:ℚ) (303102955832,303102955843) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw117,pw51,![pw118,pw119,pw120,pw121]⟩

private def pw122 := cornerPower qLo qHi (213323/33554432:ℚ) (3298325586,3298325589) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (33243467/33554432:ℚ) (9853512586439,9853512586443) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (30719669/33554432:ℚ) (8694468980799,8694468980810) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (3359051/33554432:ℚ) (260481696040,260481696049) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw117,pw68,![pw122,pw123,pw124,pw125]⟩

private def pw126 := cornerPower qLo qHi (20087/33554432:ℚ) (77970024,77970027) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (33010057/33554432:ℚ) (9744084307084,9744084307089) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (29904503/33554432:ℚ) (8331645650322,8331645650335) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (4174217/33554432:ℚ) (367562990095,367562990106) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw71,pw68,![pw126,pw127,pw128,pw129]⟩

private def gap13Cap : ℚ := cornerBlendUpper qHi (-29/32:ℚ) (-7/8:ℚ) pw80.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((-29/32:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw80 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw130 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.1)

private def pw131 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.1)

private def gap14Cap : ℚ := cornerBlendUpper qHi (-1/32:ℚ) (-1/64:ℚ) pw131.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((-1/64:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw131 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0001011011110 : Fin 3 → ℚ := ![(408093/524288:ℚ), (13283867/16777216:ℚ), (1662181/131072:ℚ)]

private def mixed_0001011011110 : ℚ := (117215/8192:ℚ)

private def form_0001011011110 : CornerBilinear := cornerBilinearOf 1 shift_0001011011110 mixed_0001011011110

private theorem check_0001011011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001011011110) (cross:=mixed_0001011011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001011011110) (ps:=profiles) box_0001011011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt23 pt21 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw115,pw35,pw15,pw116] (by decide +kernel) (gx:=gap13Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_0001011011111 : RayRectangle := box_000101101111.half true true

private theorem check_0001011011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011011111 :=
  adaptiveCornerCheck_omitted (r:=box_0001011011111) (main:=1) ![⟨(8322777298077,8322777298090),
    (9440428223900,9440428223913),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4572473707,4572473710),
    (877914951986,877914952028),
    (0,0)⟩,⟨(334358031722,334358031733),
    (3174304101681,3174304101751),
    (2504042796019,2504042796085)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000101101111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101101111 :=
  adaptiveCornerCheck_split box_000101101111 true check_0001011011110 check_0001011011111

private theorem check_00010110111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010110111 :=
  adaptiveCornerCheck_split box_00010110111 false check_000101101110 check_000101101111

private theorem check_0001011011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011011 :=
  adaptiveCornerCheck_split box_0001011011 true check_00010110110 check_00010110111

private theorem check_000101101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101101 :=
  adaptiveCornerCheck_split box_000101101 false check_0001011010 check_0001011011

private theorem check_00010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010110 :=
  adaptiveCornerCheck_split box_00010110 true check_000101100 check_000101101

private def box_00010111 : RayRectangle := box_0001011.half false true

private def box_000101110 : RayRectangle := box_00010111.half true false

private def pw132 := cornerPower qLo qHi (540819/33554432:ℚ) (14409236609,14409236612) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (30916461/33554432:ℚ) (8782912333758,8782912333768) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (27803795/33554432:ℚ) (7423256149256,7423256149274) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (7847789/33554432:ℚ) (999734277254,999734277273) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw22,pw81,![pw132,pw133,pw134,pw135]⟩

private def shift_000101110 : Fin 3 → ℚ := ![(540033/1048576:ℚ), (8945873/16777216:ℚ), (608447/262144:ℚ)]

private def mixed_000101110 : ℚ := (214435/65536:ℚ)

private def form_000101110 : CornerBilinear := cornerBilinearOf 1 shift_000101110 mixed_000101110

private theorem check_000101110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000101110) (cross:=mixed_000101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000101110) (ps:=profiles) box_000101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt19 pt15 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw97,pw16,pw15,pw54] (by decide +kernel) (gx:=gap9Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_000101111 : RayRectangle := box_00010111.half true true

private def pw136 := cornerPower qLo qHi (0:ℚ) (0,0) (HlawkaLower.criticalCornerPowers.1.2.2.1)

private def pw137 := cornerPower qLo qHi (75171/8388608:ℚ) (5682874463,5682874466) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (8313437/8388608:ℚ) (9858342934167,9858342934171) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (7415203/8388608:ℚ) (8224292407466,8224292407480) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (973405/8388608:ℚ) (329178830165,329178830176) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw71,pw136,![pw137,pw138,pw139,pw140]⟩

private def pw141 := cornerPower qLo qHi (128161/2097152:ℚ) (119139341476,119139341482) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (1968991/2097152:ℚ) (9048861373758,9048861373767) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (1701025/2097152:ℚ) (7176231787308,7176231787327) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (396127/2097152:ℚ) (712543415696,712543415711) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw22,pw136,![pw141,pw142,pw143,pw144]⟩

private def gap15Cap : ℚ := 4*(pw51.cert.values.hi)

private theorem gap15 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_uniform pw51 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_000101111 : Fin 3 → ℚ := ![(86815/524288:ℚ), (528411/2097152:ℚ), (-2284797/1048576:ℚ)]

private def mixed_000101111 : ℚ := (-4749/2048:ℚ)

private def form_000101111 : CornerBilinear := cornerBilinearOf 1 shift_000101111 mixed_000101111

private theorem check_000101111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000101111) (cross:=mixed_000101111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000101111) (ps:=profiles) box_000101111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt26 pt25 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw106,pw35,pw15,pw33] (by decide +kernel) (gx:=gap9Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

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

private def pw145 := cornerPower qLo qHi (456517/33554432:ℚ) (11015283511,11015283515) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (25622341/33554432:ℚ) (6521561931898,6521561931920) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (24709307/33554432:ℚ) (6157088571252,6157088571275) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (17233733/33554432:ℚ) (3478232100848,3478232100876) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw145,pw146,pw147,pw148]⟩

private def gap16Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw149 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw150 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.1)

private def shift_000110 : Fin 3 → ℚ := ![(65415/262144:ℚ), (1021135/4194304:ℚ), (-2038125/4194304:ℚ)]

private def mixed_000110 : ℚ := (155359/524288:ℚ)

private def form_000110 : CornerBilinear := cornerBilinearOf 1 shift_000110 mixed_000110

private theorem check_000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000110) (cross:=mixed_000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000110) (ps:=profiles) box_000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt6 pt3 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw149,pw80,pw15,pw150] (by decide +kernel) (gx:=gap16Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_000111 : RayRectangle := box_00011.half true true

private def pw151 := cornerPower qLo qHi (5893359/33554432:ℚ) (634950603994,634950604009) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (27661073/33554432:ℚ) (7362951985911,7362951985929) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (22670575/33554432:ℚ) (5371566121564,5371566121590) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (10883857/33554432:ℚ) (1678825428334,1678825428357) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw3,pw136,![pw151,pw152,pw153,pw154]⟩

private def gap17Cap : ℚ := 4*(pw31.cert.values.hi)

private theorem gap17 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_uniform pw31 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw155 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw156 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_000111 : Fin 3 → ℚ := ![(351521/4194304:ℚ), (3198291/16777216:ℚ), (-1462187/2097152:ℚ)]

private def mixed_000111 : ℚ := (-384401/1048576:ℚ)

private def form_000111 : CornerBilinear := cornerBilinearOf 1 shift_000111 mixed_000111

private theorem check_000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000111) (cross:=mixed_000111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000111) (ps:=profiles) box_000111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt27 pt28 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw52,pw16,pw155,pw156] (by decide +kernel) (gx:=gap16Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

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

private theorem check_00100000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000010 :=
  adaptiveCornerCheck_omitted (r:=box_00100000010) (main:=1) ![⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(13717421123,13717421127),
    (0,0),
    (1316872427980,1316872428031)⟩,⟨(175838397709,175838397717),
    (2962962962958,2962962963027),
    (1316872427980,1316872428031)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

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

private def box_001000010000 : RayRectangle := box_00100001000.half false false

private def box_0010000100000 : RayRectangle := box_001000010000.half true false

private def box_00100001000000 : RayRectangle := box_0010000100000.half true false

private def pw157 := cornerPower qLo qHi (235427/16777216:ℚ) (11568595379,11568595383) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (16672861/16777216:ℚ) (9901594161243,9901594161246) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (14784419/16777216:ℚ) (8183908778377,8183908778391) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (1861725/16777216:ℚ) (306669712136,306669712146) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw71,pw130,![pw157,pw158,pw159,pw160]⟩

private def pw161 := cornerPower qLo qHi (27/32:ℚ) (7639265736443,7639265736460) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (41871/2097152:ℚ) (20230795755,20230795759) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (2055281/2097152:ℚ) (9685405019522,9685405019527) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (1811343/2097152:ℚ) (7927752536432,7927752536447) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (285809/2097152:ℚ) (424746055248,424746055260) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw161,pw136,![pw162,pw163,pw164,pw165]⟩

private def pw166 := cornerPower qLo qHi (856801/33554432:ℚ) (29878644934,29878644938) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (32959775/33554432:ℚ) (9720569970827,9720569970832) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (28906209/33554432:ℚ) (7895139438559,7895139438574) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (4386079/33554432:ℚ) (397567368988,397567369000) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw161,pw130,![pw166,pw167,pw168,pw169]⟩

private def pw170 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap18Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-27/32:ℚ) pw170.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-27/32:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw170 (B:=(27/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw171 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap19Cap : ℚ := 4*(pw171.cert.values.hi)

private theorem gap19 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_uniform pw171 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_00100001000000 : Fin 3 → ℚ := ![(38759/131072:ℚ), (1534369/4194304:ℚ), (-253279/65536:ℚ)]

private def mixed_00100001000000 : ℚ := (-16695/4096:ℚ)

private def form_00100001000000 : CornerBilinear := cornerBilinearOf 1 shift_00100001000000 mixed_00100001000000

private theorem check_00100001000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100001000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100001000000) (cross:=mixed_00100001000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100001000000) (ps:=profiles) box_00100001000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt30 pt31 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw115,pw35,pw155,pw116] (by decide +kernel) (gx:=gap18Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_00100001000001 : RayRectangle := box_0010000100000.half true true

private theorem check_00100001000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100001000001 :=
  adaptiveCornerCheck_omitted (r:=box_00100001000001) (main:=1) ![⟨(7864698390614,7864698390629),
    (9248618931175,9248618931191),
    (9053944576526,9053944576545)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8694593040,8694593044),
    (585276634656,585276634690),
    (877914951986,877914952028)⟩,⟨(388881795969,388881795981),
    (3276303236396,3276303236466),
    (2740331535159,2740331535227)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010000100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000100000 :=
  adaptiveCornerCheck_split box_0010000100000 true check_00100001000000 check_00100001000001

private def box_0010000100001 : RayRectangle := box_001000010000.half true true

private theorem check_0010000100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000100001 :=
  adaptiveCornerCheck_omitted (r:=box_0010000100001) (main:=1) ![⟨(7864698390614,7864698390629),
    (9248618931175,9248618931191),
    (9053944576526,9053944576545)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(26083779124,26083779128),
    (877914951986,877914952028),
    (1316872427980,1316872428031)⟩,⟨(334358031722,334358031733),
    (3174304101681,3174304101751),
    (2504042796019,2504042796085)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001000010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000010000 :=
  adaptiveCornerCheck_split box_001000010000 true check_0010000100000 check_0010000100001

private def box_001000010001 : RayRectangle := box_00100001000.half false true

private def pw172 := cornerPower qLo qHi (721517/16777216:ℚ) (68263887553,68263887558) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (16579987/16777216:ℚ) (9814317234498,9814317234502) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (14353005/16777216:ℚ) (7808649002817,7808649002833) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (1899923/16777216:ℚ) (316702140777,316702140788) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw161,pw51,![pw172,pw173,pw174,pw175]⟩

private def pw176 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw177 := cornerPower qLo qHi (1070261/33554432:ℚ) (42509275697,42509275702) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (32484171/33554432:ℚ) (9499193484625,9499193484631) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (28333237/33554432:ℚ) (7648541798151,7648541798168) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (5221195/33554432:ℚ) (524061231766,524061231779) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw176,pw136,![pw177,pw178,pw179,pw180]⟩

private def pw181 := cornerPower qLo qHi (1872949/33554432:ℚ) (103201747308,103201747314) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (32730059/33554432:ℚ) (9613410472790,9613410472796) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (28087349/33554432:ℚ) (7543603580502,7543603580520) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (4418507/33554432:ℚ) (402236226271,402236226283) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw176,pw51,![pw181,pw182,pw183,pw184]⟩

private def pw185 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def gap20Cap : ℚ := cornerBlendUpper qHi (-27/32:ℚ) (-13/16:ℚ) pw185.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((-27/32:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw185 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap21Cap : ℚ := 4*(pw68.cert.values.hi)

private theorem gap21 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_uniform pw68 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_001000010001 : Fin 3 → ℚ := ![(123963/524288:ℚ), (5298505/16777216:ℚ), (-261935/131072:ℚ)]

private def mixed_001000010001 : ℚ := (-14795/8192:ℚ)

private def form_001000010001 : CornerBilinear := cornerBilinearOf 1 shift_001000010001 mixed_001000010001

private theorem check_001000010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000010001) (cross:=mixed_001000010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000010001) (ps:=profiles) box_001000010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt33 pt34 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw106,pw35,pw80,pw116] (by decide +kernel) (gx:=gap20Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_00100001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100001000 :=
  adaptiveCornerCheck_split box_00100001000 false check_001000010000 check_001000010001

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

private def pw186 := cornerPower qLo qHi (1354653/16777216:ℚ) (185270992326,185270992334) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (16471139/16777216:ℚ) (9712392431634,9712392431639) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (13937565/16777216:ℚ) (7453465242229,7453465242247) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (1791075/16777216:ℚ) (288430198001,288430198011) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw176,pw81,![pw186,pw187,pw188,pw189]⟩

private def pw190 := cornerPower qLo qHi (3623771/33554432:ℚ) (293759857771,293759857781) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (32027813/33554432:ℚ) (9288550048588,9288550048596) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (26692443/33554432:ℚ) (6958500156205,6958500156225) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (4764837/33554432:ℚ) (453340340891,453340340903) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw22,pw81,![pw190,pw191,pw192,pw193]⟩

private def gap22Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-3/4:ℚ) pw32.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap23Cap : ℚ := 4*(pw51.cert.values.hi)

private theorem gap23 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_uniform pw51 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0010000101 : Fin 3 → ℚ := ![(68261/1048576:ℚ), (740715/4194304:ℚ), (265581/1048576:ℚ)]

private def mixed_0010000101 : ℚ := (32925/32768:ℚ)

private def form_0010000101 : CornerBilinear := cornerBilinearOf 1 shift_0010000101 mixed_0010000101

private theorem check_0010000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010000101) (cross:=mixed_0010000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010000101) (ps:=profiles) box_0010000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt36 pt27 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw69,pw35,pw80,pw70] (by decide +kernel) (gx:=gap22Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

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

private theorem check_0010000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000111 :=
  adaptiveCornerCheck_omitted (r:=box_0010000111) (main:=1) ![⟨(6762016379352,6762016379372),
    (8856253776909,8856253776931),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(370370370368,370370370380),
    (3756064194031,3756064194101),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000011 :=
  adaptiveCornerCheck_split box_001000011 false check_0010000110 check_0010000111

private theorem check_00100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100001 :=
  adaptiveCornerCheck_split box_00100001 true check_001000010 check_001000011

private theorem check_0010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000 :=
  adaptiveCornerCheck_split box_0010000 false check_00100000 check_00100001

private def box_0010001 : RayRectangle := box_001000.half true true

private def box_00100010 : RayRectangle := box_0010001.half false false

private def box_001000100 : RayRectangle := box_00100010.half false false

private def pw194 := cornerPower qLo qHi (2868795/33554432:ℚ) (202852425382,202852425391) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (34879941/33554432:ℚ) (10633306719746,10633306719754) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (32228923/33554432:ℚ) (9381162522160,9381162522167) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw0,pw31,![pw194,pw195,pw196,pw194]⟩

private def pw197 := cornerPower qLo qHi (798603/4194304:ℚ) (721615077224,721615077239) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (4444277/4194304:ℚ) (10960942080863,10960942080872) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (3944331/4194304:ℚ) (9071995293546,9071995293555) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw197,pw198,pw199,pw197]⟩

private def pw200 := cornerPower qLo qHi (1874703/16777216:ℚ) (310064915840,310064915851) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (16999665/16777216:ℚ) (10210963552471,10210963552476) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (15506191/16777216:ℚ) (8826141336314,8826141336324) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (826127/16777216:ℚ) (84603280959,84603280965) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw42,pw31,![pw200,pw201,pw202,pw203]⟩

private def pw204 := cornerPower qLo qHi (7319841/33554432:ℚ) (895254122305,895254122323) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (34623199/33554432:ℚ) (10509520709870,10509520709877) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (30388513/33554432:ℚ) (8546386176219,8546386176231) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (5222689/33554432:ℚ) (524298925674,524298925688) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw42,pw13,![pw204,pw205,pw206,pw207]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw69.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw69 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001000100 : Fin 3 → ℚ := ![(218371/1048576:ℚ), (2072585/8388608:ℚ), (-2229373/2097152:ℚ)]

private def mixed_001000100 : ℚ := (-25203/65536:ℚ)

private def form_001000100 : CornerBilinear := cornerBilinearOf 1 shift_001000100 mixed_001000100

private theorem check_001000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000100) (cross:=mixed_001000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000100) (ps:=profiles) box_001000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt39 pt40 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw36,pw16,pw70] (by decide +kernel) (gx:=gap3Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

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

private def pw208 := cornerPower qLo qHi (13757465/33554432:ℚ) (2433796892681,2433796892708) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (36574183/33554432:ℚ) (11463488842629,11463488842643) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (30534681/33554432:ℚ) (8611632267978,8611632267990) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw208,pw209,pw210,pw208]⟩

private def pw211 := cornerPower qLo qHi (3683805/8388608:ℚ) (2713595268877,2713595268904) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (8899107/8388608:ℚ) (10981575084530,10981575084540) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (7353821/8388608:ℚ) (8116650456514,8116650456528) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (3159517/8388608:ℚ) (2127483567146,2127483567171) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw42,pw3,![pw211,pw212,pw213,pw214]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw33.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw33 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw215 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.1)

private def shift_00100100 : Fin 3 → ℚ := ![(164297/1048576:ℚ), (3608569/16777216:ℚ), (-3922145/4194304:ℚ)]

private def mixed_00100100 : ℚ := (-23369/131072:ℚ)

private def form_00100100 : CornerBilinear := cornerBilinearOf 1 shift_00100100 mixed_00100100

private theorem check_00100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100100) (cross:=mixed_00100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100100) (ps:=profiles) box_00100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt42 pt41 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw17,pw16,pw215] (by decide +kernel) (gx:=gap3Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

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

private def pw216 := cornerPower qLo qHi (5387919/33554432:ℚ) (550831268712,550831268726) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (32360817/33554432:ℚ) (9442084518181,9442084518187) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (26359439/33554432:ℚ) (6821410269768,6821410269788) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (3000689/33554432:ℚ) (217831661510,217831661519) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw22,pw31,![pw216,pw217,pw218,pw219]⟩

private def pw220 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw221 := cornerPower qLo qHi (3956669/33554432:ℚ) (337667174386,337667174397) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (29597763/33554432:ℚ) (8196601159478,8196601159492) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (24928189/33554432:ℚ) (6243758064021,6243758064044) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (8626243/33554432:ℚ) (1161410957596,1161410957616) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw220,pw136,![pw221,pw222,pw223,pw224]⟩

private def pw225 := cornerPower qLo qHi (7326451/33554432:ℚ) (896535802898,896535802916) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (30422285/33554432:ℚ) (8561444962059,8561444962071) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (24103667/33554432:ℚ) (5919616233575,5919616233599) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (5256461/33554432:ℚ) (529682620683,529682620696) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw220,pw31,![pw225,pw226,pw227,pw228]⟩

private def pw229 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.1)

private def gap26Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-5/8:ℚ) pw229.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw229 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap27Cap : ℚ := 4*(pw81.cert.values.hi)

private theorem gap27 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_uniform pw81 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_00101000 : Fin 3 → ℚ := ![(191059/2097152:ℚ), (1645041/8388608:ℚ), (-1434825/2097152:ℚ)]

private def mixed_00101000 : ℚ := (-32439/262144:ℚ)

private def form_00101000 : CornerBilinear := cornerBilinearOf 1 shift_00101000 mixed_00101000

private theorem check_00101000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00101000) (cross:=mixed_00101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00101000) (ps:=profiles) box_00101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt44 pt45 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw16,pw185,pw54] (by decide +kernel) (gx:=gap26Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private def box_00101001 : RayRectangle := box_0010100.half true true

private def pw230 := cornerPower qLo qHi (9017495/33554432:ℚ) (1246002715876,1246002715896) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (32925545/33554432:ℚ) (9704574338027,9704574338032) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (25794711/33554432:ℚ) (6591235232344,6591235232366) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (628887/33554432:ℚ) (18301588579,18301588582) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw22,pw13,![pw230,pw231,pw232,pw233]⟩

private def pw234 := cornerPower qLo qHi (5509299/16777216:ℚ) (1711885857618,1711885857641) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (15462221/16777216:ℚ) (8786506166523,8786506166534) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (11800755/16777216:ℚ) (5725345749667,5725345749692) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (782157/16777216:ℚ) (77578214821,77578214826) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw220,pw13,![pw234,pw235,pw236,pw237]⟩

private def shift_00101001 : Fin 3 → ℚ := ![(221191/2097152:ℚ), (3763107/16777216:ℚ), (-953925/1048576:ℚ)]

private def mixed_00101001 : ℚ := (-62571/262144:ℚ)

private def form_00101001 : CornerBilinear := cornerBilinearOf 1 shift_00101001 mixed_00101001

private theorem check_00101001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00101001) (cross:=mixed_00101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00101001) (ps:=profiles) box_00101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt47 pt46 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw149,pw35,pw185,pw52] (by decide +kernel) (gx:=gap26Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private theorem check_0010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010100 :=
  adaptiveCornerCheck_split box_0010100 true check_00101000 check_00101001

private def box_0010101 : RayRectangle := box_001010.half false true

private def pw238 := cornerPower qLo qHi (13054755/33554432:ℚ) (2239727725671,2239727725696) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (28888285/33554432:ℚ) (7887381545022,7887381545038) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (21443363/33554432:ℚ) (4918050188532,4918050188558) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (3722461/33554432:ℚ) (306540617885,306540617895) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw238,pw239,pw240,pw241]⟩

private def gap28Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap29Cap : ℚ := 4*(pw31.cert.values.hi)

private theorem gap29 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_uniform pw31 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw242 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def shift_0010101 : Fin 3 → ℚ := ![(80231/1048576:ℚ), (3137097/16777216:ℚ), (-105155/131072:ℚ)]

private def mixed_0010101 : ℚ := (-99467/524288:ℚ)

private def form_0010101 : CornerBilinear := cornerBilinearOf 1 shift_0010101 mixed_0010101

private theorem check_0010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010101) (cross:=mixed_0010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010101) (ps:=profiles) box_0010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt48 pt29 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw242,pw15,pw32,pw149] (by decide +kernel) (gx:=gap28Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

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

private def pw243 := cornerPower qLo qHi (1812231/2097152:ℚ) (7933913428621,7933913428636) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (2382073/2097152:ℚ) (12237375886890,12237375886910) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw243,pw244,pw243,pw243]⟩

private def pw245 := cornerPower qLo qHi (15719181/33554432:ℚ) (3006354471973,3006354472000) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (34612467/33554432:ℚ) (10504358020469,10504358020475) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (28302093/33554432:ℚ) (7635220818516,7635220818532) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (11524877/33554432:ℚ) (1838219461509,1838219461533) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw71,pw3,![pw245,pw246,pw247,pw248]⟩

private def pw249 := cornerPower qLo qHi (15524191/16777216:ℚ) (8842385772715,8842385772725) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (18030241/16777216:ℚ) (11209344578127,11209344578139) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (13427039/16777216:ℚ) (7025403769994,7025403770014) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw71,pw0,![pw249,pw250,pw251,pw251]⟩

private def gap30Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-7/8:ℚ) pw80.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw80 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap31Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw252 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_001100 : Fin 3 → ℚ := ![(113203/1048576:ℚ), (1646007/8388608:ℚ), (-7577383/8388608:ℚ)]

private def mixed_001100 : ℚ := (-45485/524288:ℚ)

private def form_001100 : CornerBilinear := cornerBilinearOf 1 shift_001100 mixed_001100

private theorem check_001100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001100) (cross:=mixed_001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001100) (ps:=profiles) box_001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt50 pt51 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw252,pw15,pw80] (by decide +kernel) (gx:=gap30Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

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

private def pw253 := cornerPower qLo qHi (7344395/16777216:ℚ) (2700055678633,2700055678660) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (9432821/16777216:ℚ) (4014535178957,4014535178985) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (24121611/16777216:ℚ) (17779807407500,17779807407572) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw136,pw0,![pw253,pw253,pw254,pw255]⟩

private def pw256 := cornerPower qLo qHi (14089357/33554432:ℚ) (2527511054955,2527511054982) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (19465075/33554432:ℚ) (4218578930001,4218578930028) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw136,pw136,![pw256,pw257,pw256,pw257]⟩

private def gap32Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap32 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap33Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap33 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw258 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.1)

private def pw259 := cornerPower (2-qHi) (2-qLo) (32/47:ℚ) (8525313722457,8525313722495) (by decide +kernel)

private def shift_010 : Fin 3 → ℚ := ![(96305/4194304:ℚ), (2687859/16777216:ℚ), (-12000931/16777216:ℚ)]

private def mixed_010 : ℚ := (-152285/2097152:ℚ)

private def form_010 : CornerBilinear := cornerBilinearOf 1 shift_010 mixed_010

private theorem check_010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010) (cross:=mixed_010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010) (ps:=profiles) box_010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt29 pt53 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw258,pw170,pw170,pw259] (by decide +kernel) (gx:=gap32Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def pw260 := cornerPower qLo qHi (2583443/4194304:ℚ) (4639029927961,4639029927988) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (3708013/4194304:ℚ) (8225739207207,8225739207221) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (486291/4194304:ℚ) (328737818853,328737818864) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw260,pw261,pw260,pw262]⟩

private def pw263 := cornerPower qLo qHi (9916079/33554432:ℚ) (1448455441180,1448455441202) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (23638353/33554432:ℚ) (5739517846370,5739517846394) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (18304687/33554432:ℚ) (3826991942905,3826991942932) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (15249745/33554432:ℚ) (2865302355146,2865302355174) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw13,pw136,![pw263,pw264,pw265,pw266]⟩

private def pw267 := cornerPower qLo qHi (3108665/4194304:ℚ) (6220404088765,6220404088788) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (3182791/4194304:ℚ) (6457128332022,6457128332044) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (2060089/4194304:ℚ) (3240446930581,3240446930609) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (37063/4194304:ℚ) (5558170526,5558170529) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw267,pw268,pw269,pw270]⟩

private def gap34Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap34 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01100 : Fin 3 → ℚ := ![(2681/65536:ℚ), (2838417/16777216:ℚ), (-6743689/8388608:ℚ)]

private def mixed_01100 : ℚ := (-11191/131072:ℚ)

private def form_01100 : CornerBilinear := cornerBilinearOf 1 shift_01100 mixed_01100

private theorem check_01100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100) (cross:=mixed_01100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100) (ps:=profiles) box_01100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt55 pt56 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw32,pw155,pw258,pw34] (by decide +kernel) (gx:=gap2Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

private def box_01101 : RayRectangle := box_0110.half true true

private def pw271 := cornerPower qLo qHi (18010173/16777216:ℚ) (11189576686657,11189576686668) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (15544259/16777216:ℚ) (8860509507822,8860509507832) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (9621565/16777216:ℚ) (4142595063502,4142595063530) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw271,pw272,pw273,pw273]⟩

private def pw274 := cornerPower qLo qHi (40395873/33554432:ℚ) (13419228311495,13419228311525) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (26712991/33554432:ℚ) (6966992227421,6966992227441) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (15230049/33554432:ℚ) (2859439073130,2859439073157) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw274,pw275,pw276,pw276]⟩

private def pw277 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.1)

private def shift_01101 : Fin 3 → ℚ := ![(166279/4194304:ℚ), (425803/2097152:ℚ), (-456981/524288:ℚ)]

private def mixed_01101 : ℚ := (-173751/2097152:ℚ)

private def form_01101 : CornerBilinear := cornerBilinearOf 1 shift_01101 mixed_01101

private theorem check_01101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101) (cross:=mixed_01101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101) (ps:=profiles) box_01101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt55 pt58 pt57 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw277,pw15,pw229,pw37] (by decide +kernel) (gx:=gap2Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private theorem check_0110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_split box_0110 true check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half false true

private def pw278 := cornerPower qLo qHi (44888671/33554432:ℚ) (15860556719655,15860556719707) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (22220193/33554432:ℚ) (5203414702762,5203414702788) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (11334239/33554432:ℚ) (1790259544448,1790259544472) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw136,pw0,![pw278,pw279,pw280,pw280]⟩

private def gap35Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap35 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw281 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def pw282 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.1)

private def shift_0111 : Fin 3 → ℚ := ![(10513/2097152:ℚ), (2687859/16777216:ℚ), (-7011049/8388608:ℚ)]

private def mixed_0111 : ℚ := (-9985/131072:ℚ)

private def form_0111 : CornerBilinear := cornerBilinearOf 1 shift_0111 mixed_0111

private theorem check_0111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111) (cross:=mixed_0111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111) (ps:=profiles) box_0111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt56 pt59 pt54 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw281,pw185,pw282,pw37] (by decide +kernel) (gx:=gap17Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private theorem check_011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 false check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 true check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def pw283 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw284 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pt61 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw283,pw283,pw283,pw284]⟩

private def pw285 := cornerPower qLo qHi (65863155/33554432:ℚ) (29122177833904,29122177834116) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (1245709/33554432:ℚ) (54072365953,54072365958) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw285,pw286,pw286,pw286]⟩

private def gap36Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap36 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw287 := cornerPower (2-qHi) (2-qLo) (32/63:ℚ) (7549181744902,7549181744960) (by decide +kernel)

private def pw288 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_1 : Fin 3 → ℚ := ![(-2134847/33554432:ℚ), (3354551/33554432:ℚ), (-26023029/33554432:ℚ)]

private def mixed_1 : ℚ := (-6259689/33554432:ℚ)

private def form_1 : CornerBilinear := cornerBilinearOf 1 shift_1 mixed_1

private theorem check_1 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1) (cross:=mixed_1)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1) (ps:=profiles) box_1 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt53 pt60 pt61 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw287,pw258,pw282,pw288] (by decide +kernel) (gx:=gap35Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private theorem check_root : AdaptiveCornerCheck 1 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 8 → Fin 4 → ℚ := ![![(59/660:ℚ), (1181/2640:ℚ), (1223/2640:ℚ), (0:ℚ)], ![(177/2000:ℚ), (3543/8000:ℚ), (3669/8000:ℚ), (1/100:ℚ)], ![(607/7920:ℚ), (911/1980:ℚ), (1223/2640:ℚ), (0:ℚ)], ![(607/8000:ℚ), (911/2000:ℚ), (3669/8000:ℚ), (1/100:ℚ)], ![(79/990:ℚ), (1181/2640:ℚ), (749/1584:ℚ), (0:ℚ)], ![(79/1000:ℚ), (3543/8000:ℚ), (749/1600:ℚ), (1/100:ℚ)], ![(607/7920:ℚ), (223/495:ℚ), (749/1584:ℚ), (0:ℚ)], ![(607/8000:ℚ), (223/500:ℚ), (749/1600:ℚ), (1/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(1223/2640:ℚ), (1181/2640:ℚ), (59/660:ℚ)], ![(959314121/2097152000:ℚ), (1863544699/4194304000:ℚ), (412131059/4194304000:ℚ)], ![(1223/2640:ℚ), (911/1980:ℚ), (607/7920:ℚ)], ![(959179381/2097152000:ℚ), (3833441279/8388608000:ℚ), (718449197/8388608000:ℚ)], ![(749/1584:ℚ), (1181/2640:ℚ), (79/990:ℚ)], ![(195780809/419430400:ℚ), (3728410983/8388608000:ℚ), (744580837/8388608000:ℚ)], ![(749/1584:ℚ), (223/495:ℚ), (607/7920:ℚ)], ![(78339883/167772160:ℚ), (3753153393/8388608000:ℚ), (718460457/8388608000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 8, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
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


end HlawkaExplicitHighZeroBox10101011Ray1
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaExplicitHighZeroBox11001000Ray1

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(41/288:ℚ), (2987/7920:ℚ), (2537/5280:ℚ), (0:ℚ)],![(2537/5280:ℚ), (2987/7920:ℚ), (41/288:ℚ)]⟩,
  ⟨![(451/3200:ℚ), (2987/8000:ℚ), (7611/16000:ℚ), (1/100:ℚ)],![(3941827953/8388608000:ℚ), (797565953/2097152000:ℚ), (251303247/1677721600:ℚ)]⟩,
  ⟨![(41/288:ℚ), (11719/31680:ℚ), (15451/31680:ℚ), (0:ℚ)],![(15451/31680:ℚ), (11719/31680:ℚ), (41/288:ℚ)]⟩,
  ⟨![(451/3200:ℚ), (11719/32000:ℚ), (15451/32000:ℚ), (1/100:ℚ)],![(2002933437/4194304000:ℚ), (3126155031/8388608000:ℚ), (251317219/1677721600:ℚ)]⟩,
  ⟨![(1427/10560:ℚ), (2987/7920:ℚ), (15451/31680:ℚ), (0:ℚ)],![(15451/31680:ℚ), (2987/7920:ℚ), (1427/10560:ℚ)]⟩,
  ⟨![(4281/32000:ℚ), (2987/8000:ℚ), (15451/32000:ℚ), (1/100:ℚ)],![(2004147747/4194304000:ℚ), (1591162461/4194304000:ℚ), (4679639/32768000:ℚ)]⟩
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

private def box_00000000 : RayRectangle := box_0000000.half false false

private def box_000000000 : RayRectangle := box_00000000.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.1)

private def pw1 := cornerPower qLo qHi (32146283/33554432:ℚ) (9343065220011,9343065220018) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (34962581/33554432:ℚ) (10673264619114,10673264619122) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw2,pw1]⟩

private def pw3 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.1)

private def pw4 := cornerPower qLo qHi (7142917/8388608:ℚ) (7750807626329,7750807626345) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (8191493/8388608:ℚ) (9630134493909,9630134493915) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (8585723/8388608:ℚ) (10374984897120,10374984897126) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw8 := cornerPower qLo qHi (1946357/2097152:ℚ) (8884550786006,8884550786016) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (2116875/2097152:ℚ) (10149469809279,10149469809283) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (2077429/2097152:ℚ) (9851350230702,9851350230706) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (13783759/16777216:ℚ) (7323520884309,7323520884328) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (15880911/16777216:ℚ) (9166581137326,9166581137334) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (16624945/16777216:ℚ) (9856530218044,9856530218047) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (14832335/16777216:ℚ) (8225987967780,8225987967793) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw11,pw12,pw13,pw14]⟩

private def pw15 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.1)

private def pw16 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.1)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-15/16:ℚ) pw16.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw17 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.1)

private def pw18 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap1Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-7/8:ℚ) pw18.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw19 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.1)

private def pw20 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.1)

private def pw21 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.1)

private def shift_000000000 : Fin 3 → ℚ := ![(47373/1048576:ℚ), (4307331/16777216:ℚ), (-1470727/2097152:ℚ)]

private def mixed_000000000 : ℚ := (421/131072:ℚ)

private def form_000000000 : CornerBilinear := cornerBilinearOf 1 shift_000000000 mixed_000000000

private theorem check_000000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000000000) (cross:=mixed_000000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000000000) (ps:=profiles) box_000000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw19,pw20,pw21,pw20] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_000000001 : RayRectangle := box_00000000.half true true

private def pw22 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw23 := cornerPower qLo qHi (12512251/16777216:ℚ) (6282036084417,6282036084440) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (16706555/16777216:ℚ) (9933328036280,9933328036283) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (16847877/16777216:ℚ) (10066836426321,10066836426324) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw22,![pw23,pw24,pw25,pw23]⟩

private def pw26 := cornerPower qLo qHi (12010901/16777216:ℚ) (5887781893119,5887781893143) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (16205205/16777216:ℚ) (9465029216731,9465029216737) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (16300651/16777216:ℚ) (9553538953099,9553538953105) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (13059477/16777216:ℚ) (6723035641734,6723035641755) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw7,pw22,![pw26,pw27,pw28,pw29]⟩

private def pw30 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap2Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw30.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw30 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw31 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.1)

private def pw32 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.1)

private def shift_000000001 : Fin 3 → ℚ := ![(3411/65536:ℚ), (2307361/8388608:ℚ), (-713407/1048576:ℚ)]

private def mixed_000000001 : ℚ := (725/65536:ℚ)

private def form_000000001 : CornerBilinear := cornerBilinearOf 1 shift_000000001 mixed_000000001

private theorem check_000000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000000001) (cross:=mixed_000000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000000001) (ps:=profiles) box_000000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt3 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw20,pw31,pw32] (by decide +kernel) (gx:=gap0Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private theorem check_00000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000000 :=
  adaptiveCornerCheck_split box_00000000 true check_000000000 check_000000001

private def box_00000001 : RayRectangle := box_0000000.half false true

private def pw33 := cornerPower qLo qHi (30137141/33554432:ℚ) (8434608327495,8434608327507) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (32777419/33554432:ℚ) (9635467404996,9635467405001) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (34331445/33554432:ℚ) (10369504412785,10369504412791) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw33,pw33,pw34,pw35]⟩

private def pw36 := cornerPower qLo qHi (23019243/33554432:ℚ) (5503093014056,5503093014081) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (31407851/33554432:ℚ) (9005194144307,9005194144317) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (31506709/33554432:ℚ) (9050160234192,9050160234201) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (27213547/33554432:ℚ) (7175039521125,7175039521144) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw3,pw22,![pw36,pw37,pw38,pw39]⟩

private def gap3Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-7/8:ℚ) pw18.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw40 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.1)

private def gap4Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw30.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw30 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00000001 : Fin 3 → ℚ := ![(52053/1048576:ℚ), (4491443/16777216:ℚ), (-1447713/2097152:ℚ)]

private def mixed_00000001 : ℚ := (503/65536:ℚ)

private def form_00000001 : CornerBilinear := cornerBilinearOf 1 shift_00000001 mixed_00000001

private theorem check_00000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00000001) (cross:=mixed_00000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00000001) (ps:=profiles) box_00000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt5 pt6 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw19,pw31,pw31] (by decide +kernel) (gx:=gap3Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private theorem check_0000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000000 :=
  adaptiveCornerCheck_split box_0000000 false check_00000000 check_00000001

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

private def box_00000010010 : RayRectangle := box_0000001001.half true false

private def pw41 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (24523135/33554432:ℚ) (6083723544592,6083723544615) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (32911743/33554432:ℚ) (9698127432880,9698127432885) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (33148545/33554432:ℚ) (9808956437640,9808956437644) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (25571711/33554432:ℚ) (6501148849197,6501148849218) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw41,pw22,![pw42,pw43,pw44,pw45]⟩

private def pw46 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw47 := cornerPower qLo qHi (22761877/33554432:ℚ) (5405894133459,5405894133484) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (33247637/33554432:ℚ) (9855471682560,9855471682564) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (32812651/33554432:ℚ) (9651888072833,9651888072838) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (23810453/33554432:ℚ) (5805889241156,5805889241180) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw41,pw46,![pw47,pw48,pw49,pw50]⟩

private def pw51 := cornerPower qLo qHi (1391323/2097152:ℚ) (5218631129515,5218631129541) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (2046683/2097152:ℚ) (9621264718537,9621264718542) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (2016549/2097152:ℚ) (9397712352565,9397712352572) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (1522395/2097152:ℚ) (6019045947734,6019045947757) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw7,pw46,![pw51,pw52,pw53,pw54]⟩

private def pw55 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.1)

private def gap5Cap : ℚ := cornerBlendUpper qHi (-31/32:ℚ) (-15/16:ℚ) pw16.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-31/32:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw56 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.1)

private def gap6Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-11/16:ℚ) pw56.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-11/16:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw56 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw57 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.1)

private def shift_00000010010 : Fin 3 → ℚ := ![(30443/524288:ℚ), (1214015/4194304:ℚ), (-346669/524288:ℚ)]

private def mixed_00000010010 : ℚ := (39/2048:ℚ)

private def form_00000010010 : CornerBilinear := cornerBilinearOf 1 shift_00000010010 mixed_00000010010

private theorem check_00000010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00000010010) (cross:=mixed_00000010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00000010010) (ps:=profiles) box_00000010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt9 pt5 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw30,pw20,pw20,pw57] (by decide +kernel) (gx:=gap5Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_00000010011 : RayRectangle := box_0000001001.half true true

private theorem check_00000010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010011 :=
  adaptiveCornerCheck_omitted (r:=box_00000010011) (main:=1) ![⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5129342821721,5129342821747),
    (8031758343689,8031758343724),
    (7596218781107,7596218781148)⟩,⟨(5722058739749,5722058739773),
    (8451144436577,8451144436606),
    (7816141442623,7816141442661)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0000001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001001 :=
  adaptiveCornerCheck_split box_0000001001 true check_00000010010 check_00000010011

private theorem check_000000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000100 :=
  adaptiveCornerCheck_split box_000000100 false check_0000001000 check_0000001001

private def box_000000101 : RayRectangle := box_00000010.half true true

private theorem check_000000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000101 :=
  adaptiveCornerCheck_omitted (r:=box_000000101) (main:=1) ![⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩,⟨(4376936354876,4376936354903),
    (8031758343689,8031758343724),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010 :=
  adaptiveCornerCheck_split box_00000010 true check_000000100 check_000000101

private def box_00000011 : RayRectangle := box_0000001.half false true

private def box_000000110 : RayRectangle := box_00000011.half true false

private def pw58 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw59 := cornerPower qLo qHi (20509711/33554432:ℚ) (4583004788305,4583004788332) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (33092623/33554432:ℚ) (9782741693114,9782741693119) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (31919089/33554432:ℚ) (9238623282553,9238623282561) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (22606863/33554432:ℚ) (5347659326589,5347659326615) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw7,pw58,![pw59,pw60,pw61,pw62]⟩

private def pw63 := cornerPower qLo qHi (19510259/33554432:ℚ) (4234110252097,4234110252125) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (32093171/33554432:ℚ) (9318610634953,9318610634961) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (30821389/33554432:ℚ) (8740143299768,8740143299779) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (23704563/33554432:ℚ) (5765018791617,5765018791642) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw3,pw58,![pw63,pw64,pw65,pw66]⟩

private def pw67 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.1)

private def gap7Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-5/8:ℚ) pw67.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw67 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw68 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.1)

private def pw69 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def shift_000000110 : Fin 3 → ℚ := ![(64659/1048576:ℚ), (4967717/16777216:ℚ), (-684167/1048576:ℚ)]

private def mixed_000000110 : ℚ := (3107/131072:ℚ)

private def form_000000110 : CornerBilinear := cornerBilinearOf 1 shift_000000110 mixed_000000110

private theorem check_000000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000000110) (cross:=mixed_000000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000000110) (ps:=profiles) box_000000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt11 pt7 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw68,pw20,pw20,pw69] (by decide +kernel) (gx:=gap3Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_000000111 : RayRectangle := box_00000011.half true true

private def box_0000001110 : RayRectangle := box_000000111.half false false

private def box_00000011100 : RayRectangle := box_0000001110.half true false

private theorem check_00000011100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000011100 :=
  adaptiveCornerCheck_omitted (r:=box_00000011100) (main:=1) ![⟨(8790356821163,8790356821174),
    (9629511313651,9629511313660),
    (9440428223900,9440428223913)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4376936354876,4376936354903),
    (7596218781107,7596218781148),
    (7142184228789,7142184228836)⟩,⟨(5324253436601,5324253436627),
    (8243344026051,8243344026083),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00000011101 : RayRectangle := box_0000001110.half true true

private theorem check_00000011101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000011101 :=
  adaptiveCornerCheck_omitted (r:=box_00000011101) (main:=1) ![⟨(8790356821163,8790356821174),
    (9629511313651,9629511313660),
    (9440428223900,9440428223913)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3669518874201,3669518874229),
    (7142184228789,7142184228836),
    (6666666666663,6666666666715)⟩,⟨(4560896427484,4560896427511),
    (7816141442623,7816141442661),
    (7142184228789,7142184228836)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0000001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001110 :=
  adaptiveCornerCheck_split box_0000001110 true check_00000011100 check_00000011101

private def box_0000001111 : RayRectangle := box_000000111.half false true

private def pw70 := cornerPower qLo qHi (29/32:ℚ) (8555388077909,8555388077921) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (10004967/16777216:ℚ) (4407265416613,4407265416641) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (16296423/16777216:ℚ) (9549611777230,9549611777236) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (15685145/16777216:ℚ) (8988131001088,8988131001098) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (11577831/16777216:ℚ) (5554872910705,5554872910730) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw70,pw58,![pw71,pw72,pw73,pw74]⟩

private def pw75 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (HlawkaLower.criticalCornerPowers.1.1)

private def pw76 := cornerPower qLo qHi (8270567/16777216:ℚ) (3259296795441,3259296795469) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (16659175/16777216:ℚ) (9888715040116,9888715040120) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (15322393/16777216:ℚ) (8660901487748,8660901487759) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (9843431/16777216:ℚ) (4295016666373,4295016666400) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw70,pw75,![pw76,pw77,pw78,pw79]⟩

private def pw80 := cornerPower qLo qHi (16044199/33554432:ℚ) (3105471380235,3105471380262) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (32821415/33554432:ℚ) (9655974335147,9655974335152) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (30093145/33554432:ℚ) (8415100471438,8415100471451) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (20238503/33554432:ℚ) (4487323673491,4487323673518) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw3,pw75,![pw80,pw81,pw82,pw83]⟩

private def gap8Cap : ℚ := cornerBlendUpper qHi (-29/32:ℚ) (-7/8:ℚ) pw18.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-29/32:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw84 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.1)

private def gap9Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-1/2:ℚ) pw84.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw84 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0000001111 : Fin 3 → ℚ := ![(38313/524288:ℚ), (5349875/16777216:ℚ), (-323047/524288:ℚ)]

private def mixed_0000001111 : ℚ := (685/16384:ℚ)

private def form_0000001111 : CornerBilinear := cornerBilinearOf 1 shift_0000001111 mixed_0000001111

private theorem check_0000001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000001111) (cross:=mixed_0000001111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000001111) (ps:=profiles) box_0000001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt14 pt12 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw67,pw20,pw16,pw68] (by decide +kernel) (gx:=gap8Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_000000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000111 :=
  adaptiveCornerCheck_split box_000000111 false check_0000001110 check_0000001111

private theorem check_00000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000011 :=
  adaptiveCornerCheck_split box_00000011 true check_000000110 check_000000111

private theorem check_0000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001 :=
  adaptiveCornerCheck_split box_0000001 false check_00000010 check_00000011

private theorem check_000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000 :=
  adaptiveCornerCheck_split box_000000 true check_0000000 check_0000001

private def box_000001 : RayRectangle := box_00000.half false true

private def box_0000010 : RayRectangle := box_000001.half true false

private def pw85 := cornerPower qLo qHi (14063999/16777216:ℚ) (7560914523304,7560914523321) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (15296129/16777216:ℚ) (8637383588399,8637383588411) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (18258303/16777216:ℚ) (11434899106486,11434899106499) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw22,pw0,![pw85,pw85,pw86,pw87]⟩

private def pw88 := cornerPower qLo qHi (10507305/16777216:ℚ) (4763107222123,4763107222150) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (14701609/16777216:ℚ) (8111374101609,8111374101624) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (14658519/16777216:ℚ) (8073725188979,8073725188993) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw22,pw22,![pw88,pw89,pw90,pw89]⟩

private def pw91 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0000010 : Fin 3 → ℚ := ![(106049/2097152:ℚ), (1126261/4194304:ℚ), (-361503/524288:ℚ)]

private def mixed_0000010 : ℚ := (2255/262144:ℚ)

private def form_0000010 : CornerBilinear := cornerBilinearOf 1 shift_0000010 mixed_0000010

private theorem check_0000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000010) (cross:=mixed_0000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000010) (ps:=profiles) box_0000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt7 pt16 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw32,pw16,pw20,pw91] (by decide +kernel) (gx:=gap2Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_0000011 : RayRectangle := box_000001.half true true

private def pw92 := cornerPower qLo qHi (14059027/33554432:ℚ) (2518892793139,2518892793166) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (30836243/33554432:ℚ) (8746820431837,8746820431848) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (27884013/33554432:ℚ) (7457230203019,7457230203037) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (22447635/33554432:ℚ) (5288084142061,5288084142087) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw22,pw75,![pw92,pw93,pw94,pw95]⟩

private def gap10Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw84.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw84 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0000011 : Fin 3 → ℚ := ![(75451/1048576:ℚ), (5247577/16777216:ℚ), (-2644513/4194304:ℚ)]

private def mixed_0000011 : ℚ := (19461/524288:ℚ)

private def form_0000011 : CornerBilinear := cornerBilinearOf 1 shift_0000011 mixed_0000011

private theorem check_0000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000011) (cross:=mixed_0000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000011) (ps:=profiles) box_0000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt15 pt17 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw56,pw20,pw19,pw32] (by decide +kernel) (gx:=gap2Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000001 :=
  adaptiveCornerCheck_split box_000001 true check_0000010 check_0000011

private theorem check_00000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000 :=
  adaptiveCornerCheck_split box_00000 false check_000000 check_000001

private def box_00001 : RayRectangle := box_0000.half false true

private def pw96 := cornerPower qLo qHi (23538023/33554432:ℚ) (5700955076990,5700955077014) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (26793625/33554432:ℚ) (7000353537590,7000353537610) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (40315239/33554432:ℚ) (13376798212454,13376798212483) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw75,pw0,![pw96,pw96,pw97,pw98]⟩

private def pw99 := cornerPower qLo qHi (10105947/33554432:ℚ) (1492658767444,1492658767466) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (26883163/33554432:ℚ) (7037467639650,7037467639669) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (23448485/33554432:ℚ) (5666621401272,5666621401296) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw75,pw75,![pw99,pw100,pw101,pw100]⟩

private def pw102 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (HlawkaLower.criticalCornerPowers.1.2.2.2.1)

private def gap11Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw84.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw84 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw103 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw104 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.1)

private def shift_00001 : Fin 3 → ℚ := ![(878119/4194304:ℚ), (6818717/16777216:ℚ), (-1884839/4194304:ℚ)]

private def mixed_00001 : ℚ := (636895/2097152:ℚ)

private def form_00001 : CornerBilinear := cornerBilinearOf 1 shift_00001 mixed_00001

private theorem check_00001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00001) (cross:=mixed_00001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00001) (ps:=profiles) box_00001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt18 pt19 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw16,pw16,pw104] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private theorem check_0000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_split box_0000 false check_00000 check_00001

private def box_0001 : RayRectangle := box_000.half true true

private def box_00010 : RayRectangle := box_0001.half false false

private def box_000100 : RayRectangle := box_00010.half true false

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

private def box_0001001000 : RayRectangle := box_000100100.half false false

private def box_00010010000 : RayRectangle := box_0001001000.half true false

private theorem check_00010010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010010000 :=
  adaptiveCornerCheck_omitted (r:=box_00010010000) (main:=1) ![⟨(7864698390614,7864698390629),
    (9248618931175,9248618931191),
    (9053944576526,9053944576545)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3009222285514,3009222285541),
    (6666666666663,6666666666715),
    (6165745954114,6165745954171)⟩,⟨(4560896427484,4560896427511),
    (7816141442623,7816141442661),
    (7142184228789,7142184228836)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010010001 : RayRectangle := box_0001001000.half true true

private theorem check_00010010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010010001 :=
  adaptiveCornerCheck_omitted (r:=box_00010010001) (main:=1) ![⟨(7864698390614,7864698390629),
    (9248618931175,9248618931191),
    (9053944576526,9053944576545)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2398568731244,2398568731270),
    (6165745954114,6165745954171),
    (5634096291049,5634096291111)⟩,⟨(3842044763828,3842044763856),
    (7371682281898,7371682281942),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001001000 :=
  adaptiveCornerCheck_split box_0001001000 true check_00010010000 check_00010010001

private def box_0001001001 : RayRectangle := box_000100100.half false true

private def pw105 := cornerPower qLo qHi (27/32:ℚ) (7639265736443,7639265736460) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (15547503/33554432:ℚ) (2954480167468,2954480167495) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (32324719/33554432:ℚ) (9425396344885,9425396344892) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (29541265/33554432:ℚ) (8171816418776,8171816418790) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (20790383/33554432:ℚ) (4682807055679,4682807055706) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw105,pw75,![pw106,pw107,pw108,pw109]⟩

private def pw110 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.1)

private def pw111 := cornerPower qLo qHi (12140529/33554432:ℚ) (1996271429187,1996271429212) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (33112049/33554432:ℚ) (9791845149651,9791845149656) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (28753935/33554432:ℚ) (7829321652667,7829321652683) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (17383409/33554432:ℚ) (3526233162617,3526233162645) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw105,pw110,![pw111,pw112,pw113,pw114]⟩

private def pw115 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw116 := cornerPower qLo qHi (1881383/4194304:ℚ) (2806360728388,2806360728415) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (3978535/4194304:ℚ) (9196999361859,9196999361868) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (3623641/4194304:ℚ) (7931065184035,7931065184050) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (2667815/4194304:ℚ) (4881442977086,4881442977113) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw115,pw75,![pw116,pw117,pw118,pw119]⟩

private def pw120 := cornerPower qLo qHi (11649159/33554432:ℚ) (1869737116087,1869737116111) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (32620679/33554432:ℚ) (9562540359079,9562540359085) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (28196729/33554432:ℚ) (7590217876939,7590217876956) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (17940615/33554432:ℚ) (3707052876986,3707052877014) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw115,pw110,![pw120,pw121,pw122,pw123]⟩

private def gap12Cap : ℚ := cornerBlendUpper qHi (-27/32:ℚ) (-13/16:ℚ) pw69.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-27/32:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw69 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw124 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap13Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-3/8:ℚ) pw124.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw124 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw125 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.1)

private def pw126 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (HlawkaLower.criticalCornerPowers.2.2.1.1)

private def shift_0001001001 : Fin 3 → ℚ := ![(48125/524288:ℚ), (2920211/8388608:ℚ), (-1172959/2097152:ℚ)]

private def mixed_0001001001 : ℚ := (5069/65536:ℚ)

private def form_0001001001 : CornerBilinear := cornerBilinearOf 1 shift_0001001001 mixed_0001001001

private theorem check_0001001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001001001) (cross:=mixed_0001001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001001001) (ps:=profiles) box_0001001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt22 pt23 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw20,pw32,pw126] (by decide +kernel) (gx:=gap12Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private theorem check_000100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100100 :=
  adaptiveCornerCheck_split box_000100100 false check_0001001000 check_0001001001

private def box_000100101 : RayRectangle := box_00010010.half false true

private def pw127 := cornerPower qLo qHi (5334103/16777216:ℚ) (1626409647861,1626409647884) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (15819863/16777216:ℚ) (9110794063588,9110794063597) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (13540265/16777216:ℚ) (7119533059143,7119533059163) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (9528407/16777216:ℚ) (4079203327205,4079203327232) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw22,pw110,![pw127,pw128,pw129,pw130]⟩

private def gap14Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-3/4:ℚ) pw30.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw30 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000100101 : Fin 3 → ℚ := ![(100875/1048576:ℚ), (5900547/16777216:ℚ), (-1160661/2097152:ℚ)]

private def mixed_000100101 : ℚ := (2771/32768:ℚ)

private def form_000100101 : CornerBilinear := cornerBilinearOf 1 shift_000100101 mixed_000100101

private theorem check_000100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100101) (cross:=mixed_000100101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100101) (ps:=profiles) box_000100101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt24 pt18 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw20,pw18,pw56] (by decide +kernel) (gx:=gap14Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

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

private def pw131 := cornerPower qLo qHi (5/16:ℚ) (1582545579396,1582545579418) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw132 := cornerPower qLo qHi (9976087/33554432:ℚ) (1462372923409,1462372923431) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (33044759/33554432:ℚ) (9760324895092,9760324895097) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (27772649/33554432:ℚ) (7410080582604,7410080582622) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (16267543/33554432:ℚ) (3174267514761,3174267514789) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw115,pw131,![pw132,pw133,pw134,pw135]⟩

private def pw136 := cornerPower qLo qHi (9003411/33554432:ℚ) (1242919672696,1242919672717) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (32072083/33554432:ℚ) (9308907558814,9308907558821) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (26648173/33554432:ℚ) (6940217257171,6940217257191) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (17392019/33554432:ℚ) (3529001768425,3529001768453) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw22,pw131,![pw136,pw137,pw138,pw139]⟩

private def pw140 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (HlawkaLower.criticalCornerPowers.2.1.2.2.1)

private def gap15Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-5/16:ℚ) pw140.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-5/16:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw140 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw141 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0001001110 : Fin 3 → ℚ := ![(117285/1048576:ℚ), (785145/2097152:ℚ), (-516895/1048576:ℚ)]

private def mixed_0001001110 : ℚ := (8277/65536:ℚ)

private def form_0001001110 : CornerBilinear := cornerBilinearOf 1 shift_0001001110 mixed_0001001110

private theorem check_0001001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001001110) (cross:=mixed_0001001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001001110) (ps:=profiles) box_0001001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt26 pt25 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw124,pw20,pw103,pw141] (by decide +kernel) (gx:=gap14Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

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

private def box_000101 : RayRectangle := box_00010.half true true

private def box_0001010 : RayRectangle := box_000101.half true false

private theorem check_0001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010 :=
  adaptiveCornerCheck_omitted (r:=box_0001010) (main:=1) ![⟨(8092541564778,8092541564792),
    (10000000000000,10000000000000),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩,⟨(1582545579396,1582545579418),
    (6666666666663,6666666666715),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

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

private def pw142 := cornerPower qLo qHi (3682441/16777216:ℚ) (904000977563,904000977580) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (16265353/16777216:ℚ) (9520770707493,9520770707499) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (13094775/16777216:ℚ) (6751859477944,6751859477965) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (7876745/16777216:ℚ) (3016761204524,3016761204551) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw22,pw102,![pw142,pw143,pw144,pw145]⟩

private def pw146 := cornerPower qLo qHi (3598287/33554432:ℚ) (290492300443,290492300453) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (28764111/33554432:ℚ) (7833713708856,7833713708872) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (21567537/33554432:ℚ) (4963265348919,4963265348946) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (20375503/33554432:ℚ) (4535563614892,4535563614919) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw75,pw102,![pw146,pw147,pw148,pw149]⟩

private def pw150 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap16Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw150.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw150 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw151 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.1)

private def shift_000110 : Fin 3 → ℚ := ![(307097/2097152:ℚ), (6707623/16777216:ℚ), (-970193/2097152:ℚ)]

private def mixed_000110 : ℚ := (186485/1048576:ℚ)

private def form_000110 : CornerBilinear := cornerBilinearOf 1 shift_000110 mixed_000110

private theorem check_000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000110) (cross:=mixed_000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000110) (ps:=profiles) box_000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt28 pt20 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw151,pw20,pw103,pw69] (by decide +kernel) (gx:=gap10Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_000111 : RayRectangle := box_00011.half true true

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

private def pw152 := cornerPower qLo qHi (6409377/33554432:ℚ) (725297953680,725297953696) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (31575201/33554432:ℚ) (9081362636284,9081362636293) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (25047903/33554432:ℚ) (6291349460528,6291349460551) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (16895137/33554432:ℚ) (3370543362673,3370543362701) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw46,pw102,![pw152,pw153,pw154,pw155]⟩

private def pw156 := cornerPower qLo qHi (1644739/16777216:ℚ) (251982579577,251982579586) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (16324803/16777216:ℚ) (9575983949829,9575983949835) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (11986749/16777216:ℚ) (5869027947659,5869027947683) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (6887619/16777216:ℚ) (2438782174182,2438782174208) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw46,pw40,![pw156,pw157,pw158,pw159]⟩

private def pw160 := cornerPower qLo qHi (2730739/16777216:ℚ) (562798118159,562798118173) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (15313651/16777216:ℚ) (8653070909889,8653070909900) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (11949325/16777216:ℚ) (5840011981968,5840011981992) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (9022195/16777216:ℚ) (3741096574902,3741096574930) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw58,pw102,![pw160,pw161,pw162,pw163]⟩

private def pw164 := cornerPower qLo qHi (600675/8388608:ℚ) (153157456215,153157456222) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (7940707/8388608:ℚ) (9167041312277,9167041312285) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (5690781/8388608:ℚ) (5406363542951,5406363542977) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (3746403/8388608:ℚ) (2787042595906,2787042595933) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw58,pw40,![pw164,pw165,pw166,pw167]⟩

private def gap17Cap : ℚ := cornerBlendUpper qHi (-11/16:ℚ) (-5/8:ℚ) pw67.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((-11/16:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw67 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw168 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap18Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw168.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw168 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw169 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def pw170 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.1)

private def shift_000111001 : Fin 3 → ℚ := ![(222919/1048576:ℚ), (983071/2097152:ℚ), (-21901/131072:ℚ)]

private def mixed_000111001 : ℚ := (61121/131072:ℚ)

private def form_000111001 : CornerBilinear := cornerBilinearOf 1 shift_000111001 mixed_000111001

private theorem check_000111001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000111001) (cross:=mixed_000111001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000111001) (ps:=profiles) box_000111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt31 pt32 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw169,pw20,pw30,pw170] (by decide +kernel) (gx:=gap17Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private theorem check_00011100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011100 :=
  adaptiveCornerCheck_split box_00011100 false check_000111000 check_000111001

private def box_00011101 : RayRectangle := box_0001110.half false true

private def pw171 := cornerPower qLo qHi (751919/33554432:ℚ) (24292902568,24292902572) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (30112047/33554432:ℚ) (8423479588333,8423479588345) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (20219601/33554432:ℚ) (4480682924038,4480682924065) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (17529135/33554432:ℚ) (3573200335723,3573200335751) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw75,pw40,![pw171,pw172,pw173,pw174]⟩

private def pw175 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (HlawkaLower.criticalCornerPowers.2.1.1)

private def shift_00011101 : Fin 3 → ℚ := ![(658781/2097152:ℚ), (8929283/16777216:ℚ), (12553/262144:ℚ)]

private def mixed_00011101 : ℚ := (106205/131072:ℚ)

private def form_00011101 : CornerBilinear := cornerBilinearOf 1 shift_00011101 mixed_00011101

private theorem check_00011101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011101) (cross:=mixed_00011101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011101) (ps:=profiles) box_00011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt33 pt29 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw175,pw19,pw68,pw67] (by decide +kernel) (gx:=gap9Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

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

private def pw176 := cornerPower qLo qHi (512347/16777216:ℚ) (39676653553,39676653557) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (16240987/16777216:ℚ) (9498175232317,9498175232323) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (11021989/16777216:ℚ) (5138162848926,5138162848952) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (6803803/16777216:ℚ) (2391911771422,2391911771448) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw58,pw17,![pw176,pw177,pw178,pw179]⟩

private def pw180 := cornerPower qLo qHi (32987/8388608:ℚ) (1540334621,1540334624) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (7831333/8388608:ℚ) (8967723270204,8967723270213) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (4751579/8388608:ℚ) (4062084209438,4062084209466) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (4161317/8388608:ℚ) (3291878095608,3291878095636) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw75,pw17,![pw180,pw181,pw182,pw183]⟩

private def pw184 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.1)

private def gap19Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw184.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw184 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw185 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (HlawkaLower.criticalCornerPowers.2.1.2.1)

private def pw186 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_000111110 : Fin 3 → ℚ := ![(1434649/2097152:ℚ), (13111389/16777216:ℚ), (2141265/1048576:ℚ)]

private def mixed_000111110 : ℚ := (494139/131072:ℚ)

private def form_000111110 : CornerBilinear := cornerBilinearOf 1 shift_000111110 mixed_000111110

private theorem check_000111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000111110) (cross:=mixed_000111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000111110) (ps:=profiles) box_000111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt35 pt34 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw185,pw19,pw56,pw186] (by decide +kernel) (gx:=gap9Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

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
  adaptiveCornerCheck_split box_00011 true check_000110 check_000111

private theorem check_0001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001 :=
  adaptiveCornerCheck_split box_0001 false check_00010 check_00011

private theorem check_000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_split box_000 true check_0000 check_0001

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half true false

private def box_00100 : RayRectangle := box_0010.half false false

private def box_001000 : RayRectangle := box_00100.half true false

private def pw187 := cornerPower qLo qHi (0:ℚ) (0,0) (HlawkaLower.criticalCornerPowers.1.2.2.1)

private def pw188 := cornerPower qLo qHi (4106803/33554432:ℚ) (358198914393,358198914404) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (37661235/33554432:ℚ) (12008186240962,12008186240979) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (29447629/33554432:ℚ) (8130800884493,8130800884508) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw0,pw187,![pw188,pw189,pw190,pw188]⟩

private def pw191 := cornerPower qLo qHi (631507/33554432:ℚ) (18422582908,18422582912) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (41311533/33554432:ℚ) (13904521983705,13904521983739) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (25797331/33554432:ℚ) (6592296364143,6592296364165) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw0,pw102,![pw191,pw192,pw193,pw191]⟩

private def pw194 := cornerPower qLo qHi (803097/33554432:ℚ) (26965252611,26965252615) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (34357529/33554432:ℚ) (10381994215777,10381994215783) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (24362727/33554432:ℚ) (6020772045337,6020772045360) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (9191705/33554432:ℚ) (1284370413403,1284370413424) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw22,pw187,![pw194,pw195,pw196,pw197]⟩

private def pw198 := cornerPower qLo qHi (4054589/33554432:ℚ) (351007645913,351007645924) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (37888451/33554432:ℚ) (12123214830824,12123214830843) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (20831805/33554432:ℚ) (4697603138804,4697603138831) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (4334019/33554432:ℚ) (390114137050,390114137062) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw22,pw102,![pw198,pw199,pw200,pw201]⟩

private def gap20Cap : ℚ := 4*(pw40.cert.values.hi)

private theorem gap20 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_uniform pw40 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw202 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw203 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def shift_001000 : Fin 3 → ℚ := ![(445299/2097152:ℚ), (7669195/16777216:ℚ), (-510755/2097152:ℚ)]

private def mixed_001000 : ℚ := (-7461/65536:ℚ)

private def form_001000 : CornerBilinear := cornerBilinearOf 1 shift_001000 mixed_001000

private theorem check_001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000) (cross:=mixed_001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000) (ps:=profiles) box_001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt38 pt39 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw168,pw202,pw32,pw203] (by decide +kernel) (gx:=gap4Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_001001 : RayRectangle := box_00100.half true true

private def pw204 := cornerPower qLo qHi (3213271/16777216:ℚ) (728379036385,728379036401) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (21952553/16777216:ℚ) (15313285013700,15313285013747) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (11601879/16777216:ℚ) (5573171118547,5573171118571) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw0,pw75,![pw204,pw205,pw206,pw204]⟩

private def pw207 := cornerPower qLo qHi (330329/1048576:ℚ) (1602870635582,1602870635604) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (1242535/1048576:ℚ) (13086561587577,13086561587604) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (592473/1048576:ℚ) (4046113935395,4046113935422) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (68185/1048576:ℚ) (131459042533,131459042540) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw22,pw75,![pw207,pw208,pw209,pw210]⟩

private def gap21Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw150.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw150 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw211 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw212 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.1)

private def shift_001001 : Fin 3 → ℚ := ![(746063/2097152:ℚ), (86969/131072:ℚ), (-4484347/4194304:ℚ)]

private def mixed_001001 : ℚ := (-90113/131072:ℚ)

private def form_001001 : CornerBilinear := cornerBilinearOf 1 shift_001001 mixed_001001

private theorem check_001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001001) (cross:=mixed_001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001001) (ps:=profiles) box_001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt41 pt40 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw211,pw212,pw57,pw169] (by decide +kernel) (gx:=gap4Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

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

private def pw213 := cornerPower qLo qHi (9993719/16777216:ℚ) (4399414777855,4399414777883) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (23560713/16777216:ℚ) (17129003377616,17129003377681) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw213,pw214,pw213,pw213]⟩

private def pw215 := cornerPower qLo qHi (7495289/16777216:ℚ) (2788506581890,2788506581917) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (17670535/16777216:ℚ) (10856976363403,10856976363412) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (893319/16777216:ℚ) (95766175409,95766175415) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw75,pw75,![pw215,pw216,pw215,pw217]⟩

private def pw218 := cornerPower qLo qHi (29559397/33554432:ℚ) (8179767609414,8179767609428) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (37549467/33554432:ℚ) (11951752084064,11951752084082) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (12782181/33554432:ℚ) (2166062610384,2166062610409) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw75,pw0,![pw218,pw219,pw220,pw220]⟩

private def gap22Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw84.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw84 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw221 := cornerPower (2-qHi) (2-qLo) (32/45:ℚ) (8680575036273,8680575036307) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.1)

private def shift_0011 : Fin 3 → ℚ := ![(832495/8388608:ℚ), (549959/1048576:ℚ), (-3594067/4194304:ℚ)]

private def mixed_0011 : ℚ := (-1007923/4194304:ℚ)

private def form_0011 : CornerBilinear := cornerBilinearOf 1 shift_0011 mixed_0011

private theorem check_0011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011) (cross:=mixed_0011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011) (ps:=profiles) box_0011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt43 pt44 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw32,pw221,pw68,pw67] (by decide +kernel) (gx:=gap11Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private theorem check_001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001 :=
  adaptiveCornerCheck_split box_001 true check_0010 check_0011

private theorem check_00 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_split box_00 true check_000 check_001

private def box_01 : RayRectangle := box_0.half false true

private def box_010 : RayRectangle := box_01.half true false

private def box_0100 : RayRectangle := box_010.half false false

private def box_01000 : RayRectangle := box_0100.half true false

private def pw222 := cornerPower qLo qHi (9764249/16777216:ℚ) (4240385600714,4240385600742) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (11207271/16777216:ℚ) (5275733328790,5275733328816) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (22347161/16777216:ℚ) (15751856018147,15751856018198) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw102,pw0,![pw222,pw222,pw223,pw224]⟩

private def pw225 := cornerPower qLo qHi (2891567/16777216:ℚ) (616231388043,616231388057) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (11280175/16777216:ℚ) (5330231016683,5330231016709) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (9691345/16777216:ℚ) (4190314582244,4190314582271) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (15474479/16777216:ℚ) (8797549078943,8797549078954) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw102,pw75,![pw225,pw226,pw227,pw228]⟩

private def pw229 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def shift_01000 : Fin 3 → ℚ := ![(-441797/4194304:ℚ), (4178885/16777216:ℚ), (-1417511/2097152:ℚ)]

private def mixed_01000 : ℚ := (-39161/262144:ℚ)

private def form_01000 : CornerBilinear := cornerBilinearOf 1 shift_01000 mixed_01000

private theorem check_01000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01000) (cross:=mixed_01000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01000) (ps:=profiles) box_01000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt20 pt46 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw68,pw69,pw69,pw229] (by decide +kernel) (gx:=gap16Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_01001 : RayRectangle := box_0100.half true true

private def box_010010 : RayRectangle := box_01001.half true false

private def pw230 := cornerPower qLo qHi (187093/33554432:ℚ) (2679058102,2679058106) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (25352917/33554432:ℚ) (6413207070542,6413207070564) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (16590123/33554432:ℚ) (3274609506095,3274609506123) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw102,pw102,![pw230,pw231,pw232,pw231]⟩

private def shift_010010 : Fin 3 → ℚ := ![(1694729/4194304:ℚ), (8868693/16777216:ℚ), (-245059/2097152:ℚ)]

private def mixed_010010 : ℚ := (911619/1048576:ℚ)

private def form_010010 : CornerBilinear := cornerBilinearOf 1 shift_010010 mixed_010010

private theorem check_010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010010) (cross:=mixed_010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010010) (ps:=profiles) box_010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt29 pt47 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw140,pw18,pw68,pw16] (by decide +kernel) (gx:=gap16Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_010011 : RayRectangle := box_01001.half true true

private def pw233 := cornerPower qLo qHi (660167/16777216:ℚ) (59295665107,59295665112) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (16117049/16777216:ℚ) (9383550116869,9383550116876) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (9048775/16777216:ℚ) (3758580324713,3758580324741) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (7728441/16777216:ℚ) (2927232667073,2927232667100) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw75,pw187,![pw233,pw234,pw235,pw236]⟩

private def pw237 := cornerPower qLo qHi (5198283/33554432:ℚ) (520420941589,520420941602) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (28356149/33554432:ℚ) (7658347239293,7658347239310) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (13586891/33554432:ℚ) (2386143125180,2386143125206) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (19967541/33554432:ℚ) (4392475442323,4392475442351) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw102,pw187,![pw237,pw238,pw239,pw240]⟩

private def gap23Cap : ℚ := 4*(pw40.cert.values.hi)

private theorem gap23 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_uniform pw40 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw241 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (HlawkaLower.criticalCornerPowers.2.2.1.2.1)

private def shift_010011 : Fin 3 → ℚ := ![(316355/4194304:ℚ), (962623/2097152:ℚ), (-1657827/4194304:ℚ)]

private def mixed_010011 : ℚ := (-466755/1048576:ℚ)

private def form_010011 : CornerBilinear := cornerBilinearOf 1 shift_010011 mixed_010011

private theorem check_010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010011) (cross:=mixed_010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010011) (ps:=profiles) box_010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt49 pt48 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw241,pw19,pw126,pw57] (by decide +kernel) (gx:=gap16Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private theorem check_01001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01001 :=
  adaptiveCornerCheck_split box_01001 true check_010010 check_010011

private theorem check_0100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0100 :=
  adaptiveCornerCheck_split box_0100 true check_01000 check_01001

private def box_0101 : RayRectangle := box_010.half false true

private def pw242 := cornerPower qLo qHi (7765579/16777216:ℚ) (2949558743639,2949558743667) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (9011637/16777216:ℚ) (3734160102476,3734160102504) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (24542795/16777216:ℚ) (18274366951587,18274366951664) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw187,pw0,![pw242,pw242,pw243,pw244]⟩

private def pw245 := cornerPower qLo qHi (9799981/33554432:ℚ) (1421668895016,1421668895037) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (23754451/33554432:ℚ) (5784260827854,5784260827878) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw187,pw187,![pw245,pw246,pw245,pw246]⟩

private def gap24Cap : ℚ := 4*(pw75.cert.values.hi)

private theorem gap24 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_uniform pw75 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw247 := cornerPower (2-qHi) (2-qLo) (32/47:ℚ) (8525313722457,8525313722495) (by decide +kernel)

private def shift_0101 : Fin 3 → ℚ := ![(-203697/2097152:ℚ), (6977235/16777216:ℚ), (-8553923/16777216:ℚ)]

private def mixed_0101 : ℚ := (-302179/2097152:ℚ)

private def form_0101 : CornerBilinear := cornerBilinearOf 1 shift_0101 mixed_0101

private theorem check_0101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101) (cross:=mixed_0101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101) (ps:=profiles) box_0101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt50 pt51 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw141,pw18,pw56,pw247] (by decide +kernel) (gx:=gap23Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private theorem check_010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_split box_010 false check_0100 check_0101

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def box_011000 : RayRectangle := box_01100.half true false

private def box_0110000 : RayRectangle := box_011000.half false false

private def box_01100000 : RayRectangle := box_0110000.half true false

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

private def box_01100010 : RayRectangle := box_0110001.half true false

private def pw248 := cornerPower qLo qHi (3164525/33554432:ℚ) (236981201340,236981201348) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (30389907/33554432:ℚ) (8547007561062,8547007561074) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (15747437/33554432:ℚ) (3014924222076,3014924222104) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (17806995/33554432:ℚ) (3663387838567,3663387838595) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw110,pw187,![pw248,pw249,pw250,pw251]⟩

private def pw252 := cornerPower qLo qHi (6377421/33554432:ℚ) (719574768156,719574768171) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (31371315/33554432:ℚ) (8988596477703,8988596477713) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (14766029/33554432:ℚ) (2722593361716,2722593361743) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (14594099/33554432:ℚ) (2672520110915,2672520110942) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw110,pw40,![pw252,pw253,pw254,pw255]⟩

private def pw256 := cornerPower qLo qHi (8558273/33554432:ℚ) (1146939996687,1146939996707) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (29190463/33554432:ℚ) (8018546457839,8018546457854) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (12752577/33554432:ℚ) (2158116747877,2158116747903) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (16607551/33554432:ℚ) (3280063439786,3280063439814) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw102,pw40,![pw256,pw257,pw258,pw259]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-1/4:ℚ) pw150.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw150 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap26Cap : ℚ := 4*(pw17.cert.values.hi)

private theorem gap26 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_uniform pw17 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01100010 : Fin 3 → ℚ := ![(31697/1048576:ℚ), (7511417/16777216:ℚ), (-778513/1048576:ℚ)]

private def mixed_01100010 : ℚ := (-73547/131072:ℚ)

private def form_01100010 : CornerBilinear := cornerBilinearOf 1 shift_01100010 mixed_01100010

private theorem check_01100010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100010) (cross:=mixed_01100010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100010) (ps:=profiles) box_01100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt53 pt54 pt50 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw203,pw16,pw84,pw67] (by decide +kernel) (gx:=gap25Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private def box_01100011 : RayRectangle := box_0110001.half true true

private theorem check_01100011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100011 :=
  adaptiveCornerCheck_omitted (r:=box_01100011) (main:=1) ![⟨(1582545579396,1582545579418),
    (5634096291049,5634096291111),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(3333333333331,3333333333358),
    (7596218781107,7596218781148),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0110001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110001 :=
  adaptiveCornerCheck_split box_0110001 true check_01100010 check_01100011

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

private def pw260 := cornerPower qLo qHi (12033933/33554432:ℚ) (1968562241219,1968562241244) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (29909107/33554432:ℚ) (8333678793968,8333678793981) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (13131891/33554432:ℚ) (2260738975261,2260738975287) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw102,pw102,![pw260,pw261,pw260,pw262]⟩

private def pw263 := cornerPower qLo qHi (7360399/33554432:ℚ) (903128983545,903128983563) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (26194033/33554432:ℚ) (6753691390888,6753691390908) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (11554703/33554432:ℚ) (1845765231365,1845765231389) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (21999729/33554432:ℚ) (5121825362946,5121825362972) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw40,pw187,![pw263,pw264,pw265,pw266]⟩

private def pw267 := cornerPower qLo qHi (14386591/33554432:ℚ) (2612543201026,2612543201052) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (27556449/33554432:ℚ) (7318860747915,7318860747933) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (10192287/33554432:ℚ) (1512921459558,1512921459580) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (14973537/33554432:ℚ) (2783484047497,2783484047524) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw40,pw102,![pw267,pw268,pw269,pw270]⟩

private def pw271 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def shift_0111000 : Fin 3 → ℚ := ![(-16241/524288:ℚ), (7254701/16777216:ℚ), (-1511215/2097152:ℚ)]

private def mixed_0111000 : ℚ := (-95271/262144:ℚ)

private def form_0111000 : CornerBilinear := cornerBilinearOf 1 shift_0111000 mixed_0111000

private theorem check_0111000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111000) (cross:=mixed_0111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111000) (ps:=profiles) box_0111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt50 pt56 pt57 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw151,pw32,pw271,pw126] (by decide +kernel) (gx:=gap18Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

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

private def pw272 := cornerPower qLo qHi (21668273/33554432:ℚ) (5000058174213,5000058174240) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (28663375/33554432:ℚ) (7790275177175,7790275177191) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (9085361/33554432:ℚ) (1260898324799,1260898324820) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (7691855/33554432:ℚ) (968433237525,968433237544) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw40,pw75,![pw272,pw273,pw274,pw275]⟩

private def pw276 := cornerPower qLo qHi (24207773/33554432:ℚ) (5960190729817,5960190729841) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (26123875/33554432:ℚ) (6725043374564,6725043374585) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (7430557/33554432:ℚ) (916811062834,916811062852) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (9346659/33554432:ℚ) (1318856757168,1318856757189) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw187,pw75,![pw276,pw277,pw278,pw279]⟩

private def gap27Cap : ℚ := 4*(pw17.cert.values.hi)

private theorem gap27 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_uniform pw17 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap28Cap : ℚ := 4*(pw102.cert.values.hi)

private theorem gap28 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_uniform pw102 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_011101 : Fin 3 → ℚ := ![(-171215/1048576:ℚ), (6977235/16777216:ℚ), (-376199/524288:ℚ)]

private def mixed_011101 : ℚ := (-49959/524288:ℚ)

private def form_011101 : CornerBilinear := cornerBilinearOf 1 shift_011101 mixed_011101

private theorem check_011101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011101) (cross:=mixed_011101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011101) (ps:=profiles) box_011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt57 pt59 pt52 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw30,pw18,pw124,pw68] (by decide +kernel) (gx:=gap27Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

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

private def pw280 := cornerPower qLo qHi (7589005/33554432:ℚ) (947989658697,947989658715) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (9188211/33554432:ℚ) (1283596686287,1283596686308) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (57920653/33554432:ℚ) (23755739199454,23755739199595) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw75,pw0,![pw280,pw280,pw281,pw282]⟩

private def pw283 := cornerPower qLo qHi (19947583/33554432:ℚ) (4385518894603,4385518894630) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (13606849/33554432:ℚ) (2391700874018,2391700874044) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (3170367/33554432:ℚ) (237674978954,237674978963) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (30384065/33554432:ℚ) (8544403561891,8544403561903) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw75,pw187,![pw283,pw284,pw285,pw286]⟩

private def pw287 := cornerPower (2-qHi) (2-qLo) (4/7:ℚ) (7927387655248,7927387655298) (by decide +kernel)

private def shift_100 : Fin 3 → ℚ := ![(-879497/4194304:ℚ), (6977235/16777216:ℚ), (-8553923/16777216:ℚ)]

private def mixed_100 : ℚ := (-2205449/8388608:ℚ)

private def form_100 : CornerBilinear := cornerBilinearOf 1 shift_100 mixed_100

private theorem check_100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100) (cross:=mixed_100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100) (ps:=profiles) box_100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt51 pt52 pt61 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw67,pw68,pw170,pw287] (by decide +kernel) (gx:=gap28Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_101 : RayRectangle := box_10.half true true

private def pw288 := cornerPower qLo qHi (39357909/33554432:ℚ) (12876848055537,12876848055562) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (27750955/33554432:ℚ) (7400908562258,7400908562276) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (5803477/33554432:ℚ) (619670615708,619670615723) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw187,pw0,![pw288,pw289,pw290,pw290]⟩

private def pw291 := cornerPower qLo qHi (51185191/33554432:ℚ) (19528698697867,19528698697958) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (15923673/33554432:ℚ) (3068577616054,3068577616082) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (853543/33554432:ℚ) (29698771314,29698771318) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw75,pw0,![pw291,pw292,pw293,pw293]⟩

private def gap29Cap : ℚ := 4*(pw75.cert.values.hi)

private theorem gap29 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_uniform pw75 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw294 := cornerPower (2-qHi) (2-qLo) (32/49:ℚ) (8379130004937,8379130004978) (by decide +kernel)

private def shift_101 : Fin 3 → ℚ := ![(-879497/4194304:ℚ), (6977235/16777216:ℚ), (-1597589/2097152:ℚ)]

private def mixed_101 : ℚ := (-26245/131072:ℚ)

private def form_101 : CornerBilinear := cornerBilinearOf 1 shift_101 mixed_101

private theorem check_101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101) (cross:=mixed_101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101) (ps:=profiles) box_101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt52 pt63 pt62 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw294,pw103,pw140,pw32] (by decide +kernel) (gx:=gap28Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private theorem check_10 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10 :=
  adaptiveCornerCheck_split box_10 true check_100 check_101

private def box_11 : RayRectangle := box_1.half false true

private def pw295 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw296 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pt65 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw295,pw295,pw295,pw296]⟩

private def pw297 := cornerPower qLo qHi (32065851/16777216:ℚ) (27918122357308,27918122357504) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (1488581/16777216:ℚ) (215130892732,215130892740) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw297,pw298,pw298,pw298]⟩

private def gap30Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap30 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw299 := cornerPower (2-qHi) (2-qLo) (16/31:ℚ) (7599480737076,7599480737133) (by decide +kernel)

private def pw300 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_11 : Fin 3 → ℚ := ![(-3784305/16777216:ℚ), (10519767/33554432:ℚ), (-19888263/33554432:ℚ)]

private def mixed_11 : ℚ := (-5331501/16777216:ℚ)

private def form_11 : CornerBilinear := cornerBilinearOf 1 shift_11 mixed_11

private theorem check_11 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11) (cross:=mixed_11)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11) (ps:=profiles) box_11 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt61 pt64 pt65 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw299,pw84,pw203,pw300] (by decide +kernel) (gx:=gap22Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private theorem check_1 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_split box_1 false check_10 check_11

private theorem check_root : AdaptiveCornerCheck 1 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 6 → Fin 4 → ℚ := ![![(41/288:ℚ), (2987/7920:ℚ), (2537/5280:ℚ), (0:ℚ)], ![(451/3200:ℚ), (2987/8000:ℚ), (7611/16000:ℚ), (1/100:ℚ)], ![(41/288:ℚ), (11719/31680:ℚ), (15451/31680:ℚ), (0:ℚ)], ![(451/3200:ℚ), (11719/32000:ℚ), (15451/32000:ℚ), (1/100:ℚ)], ![(1427/10560:ℚ), (2987/7920:ℚ), (15451/31680:ℚ), (0:ℚ)], ![(4281/32000:ℚ), (2987/8000:ℚ), (15451/32000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(2537/5280:ℚ), (2987/7920:ℚ), (41/288:ℚ)], ![(3941827953/8388608000:ℚ), (797565953/2097152000:ℚ), (251303247/1677721600:ℚ)], ![(15451/31680:ℚ), (11719/31680:ℚ), (41/288:ℚ)], ![(2002933437/4194304000:ℚ), (3126155031/8388608000:ℚ), (251317219/1677721600:ℚ)], ![(15451/31680:ℚ), (2987/7920:ℚ), (1427/10560:ℚ)], ![(2004147747/4194304000:ℚ), (1591162461/4194304000:ℚ), (4679639/32768000:ℚ)]]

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


end HlawkaExplicitHighZeroBox11001000Ray1
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaExplicitHighZeroBox10100010Ray0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(367/3960:ℚ), (2779/6336:ℚ), (14849/31680:ℚ), (0:ℚ)],![(14849/31680:ℚ), (2779/6336:ℚ), (367/3960:ℚ)]⟩,
  ⟨![(367/4000:ℚ), (2779/6400:ℚ), (14849/32000:ℚ), (1/100:ℚ)],![(3869095301/8388608000:ℚ), (29361945/67108864:ℚ), (424634787/4194304000:ℚ)]⟩,
  ⟨![(367/3960:ℚ), (619/1440:ℚ), (2521/5280:ℚ), (0:ℚ)],![(2521/5280:ℚ), (619/1440:ℚ), (367/3960:ℚ)]⟩,
  ⟨![(367/4000:ℚ), (6809/16000:ℚ), (7563/16000:ℚ), (1/100:ℚ)],![(1970854597/4194304000:ℚ), (3597629237/8388608000:ℚ), (849269569/8388608000:ℚ)]⟩,
  ⟨![(2659/31680:ℚ), (2779/6336:ℚ), (2521/5280:ℚ), (0:ℚ)],![(2521/5280:ℚ), (2779/6336:ℚ), (2659/31680:ℚ)]⟩,
  ⟨![(2659/32000:ℚ), (2779/6400:ℚ), (7563/16000:ℚ), (1/100:ℚ)],![(3941709189/8388608000:ℚ), (29361945/67108864:ℚ), (388327843/4194304000:ℚ)]⟩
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

private def pw1 := cornerPower qLo qHi (13289221/16777216:ℚ) (6911455336816,6911455336837) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (20265211/16777216:ℚ) (13490139161682,13490139161712) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw1,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (HlawkaLower.criticalCornerPowers.1.1)

private def pw4 := cornerPower qLo qHi (5861433/16777216:ℚ) (1888522322182,1888522322206) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (19304391/16777216:ℚ) (12490551285900,12490551285921) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (14250041/16777216:ℚ) (7720050909894,7720050909911) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (19409981/33554432:ℚ) (4199669711605,4199669711633) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (30921667/33554432:ℚ) (8785256526499,8785256526510) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (36187197/33554432:ℚ) (11271839052466,11271839052478) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw8,pw7,pw9]⟩

private def pw10 := cornerPower qLo qHi (4854513/33554432:ℚ) (466937539863,466937539875) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (28699919/33554432:ℚ) (7806023069418,7806023069434) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (21631729/33554432:ℚ) (4986699249494,4986699249520) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw12,pw12]⟩

private def pw13 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (HlawkaLower.criticalCornerPowers.1.2.2.2.1)

private def pw14 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.1)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw16 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.1)

private def pw17 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw18 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0000 : Fin 3 → ℚ := ![(31751/1048576:ℚ), (1820363/8388608:ℚ), (-22917/32768:ℚ)]

private def mixed_0000 : ℚ := (75027/1048576:ℚ)

private def form_0000 : CornerBilinear := cornerBilinearOf 0 shift_0000 mixed_0000

private theorem check_0000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000) (cross:=mixed_0000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000) (ps:=profiles) box_0000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw16,pw17,pw18] (by decide +kernel) (gx:=gap0Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_0001 : RayRectangle := box_000.half true true

private def box_00010 : RayRectangle := box_0001.half false false

private def box_000100 : RayRectangle := box_00010.half true false

private def pw19 := cornerPower qLo qHi (1162147/8388608:ℚ) (435935751388,435935751400) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (9323613/8388608:ℚ) (11823357065053,11823357065069) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (7453603/8388608:ℚ) (8291897987228,8291897987242) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw19,pw20,pw21,pw19]⟩

private def pw22 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw23 := cornerPower qLo qHi (4058241/16777216:ℚ) (1054526616744,1054526616763) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (16913279/16777216:ℚ) (10128844808115,10128844808119) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (12446849/16777216:ℚ) (6230071189200,6230071189223) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (8252545/16777216:ℚ) (3248047284545,3248047284572) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw22,pw3,![pw23,pw24,pw25,pw26]⟩

private def pw27 := cornerPower qLo qHi (345387/8388608:ℚ) (63711590739,63711590744) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (8043221/8388608:ℚ) (9355322120441,9355322120448) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (6636843/8388608:ℚ) (6898654107047,6898654107067) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (2442539/8388608:ℚ) (1414817393501,1414817393523) (by decide +kernel)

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

private def shift_000100 : Fin 3 → ℚ := ![(1320371/8388608:ℚ), (79163/262144:ℚ), (-761299/2097152:ℚ)]

private def mixed_000100 : ℚ := (21209/65536:ℚ)

private def form_000100 : CornerBilinear := cornerBilinearOf 0 shift_000100 mixed_000100

private theorem check_000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100) (cross:=mixed_000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100) (ps:=profiles) box_000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw35,pw36,pw14] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_000101 : RayRectangle := box_00010.half true true

private def pw37 := cornerPower qLo qHi (0:ℚ) (0,0) (HlawkaLower.criticalCornerPowers.1.2.2.1)

private def pw38 := cornerPower qLo qHi (276751/8388608:ℚ) (44845456283,44845456288) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (8665359/8388608:ℚ) (10527922444267,10527922444273) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (8111857/8388608:ℚ) (9482169358528,9482169358534) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw0,pw37,![pw38,pw39,pw40,pw38]⟩

private def pw41 := cornerPower qLo qHi (4355911/33554432:ℚ) (393241987693,393241987705) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (29521735/33554432:ℚ) (8163255374246,8163255374260) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (29198521/33554432:ℚ) (8022055074995,8022055075010) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (4032697/33554432:ℚ) (348008571258,348008571269) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw22,pw37,![pw41,pw42,pw43,pw44]⟩

private def gap3Cap : ℚ := 4*(pw31.cert.values.hi)

private theorem gap3 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_uniform pw31 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw45 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (HlawkaLower.criticalCornerPowers.2.2.1.2.1)

private def pw46 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.1)

private def pw47 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.1)

private def pw48 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (HlawkaLower.criticalCornerPowers.2.1.2.2.1)

private def shift_000101 : Fin 3 → ℚ := ![(334323/2097152:ℚ), (945397/4194304:ℚ), (-372189/1048576:ℚ)]

private def mixed_000101 : ℚ := (18133/1048576:ℚ)

private def form_000101 : CornerBilinear := cornerBilinearOf 0 shift_000101 mixed_000101

private theorem check_000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000101) (cross:=mixed_000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000101) (ps:=profiles) box_000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt7 pt6 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw46,pw47,pw48] (by decide +kernel) (gx:=gap1Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private theorem check_00010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00010 :=
  adaptiveCornerCheck_split box_00010 true check_000100 check_000101

private def box_00011 : RayRectangle := box_0001.half false true

private def pw49 := cornerPower qLo qHi (981741/4194304:ℚ) (1000974081823,1000974081842) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (3078893/4194304:ℚ) (6126247257261,6126247257284) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (3212563/4194304:ℚ) (6553122163769,6553122163791) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (1115411/4194304:ℚ) (1225434138481,1225434138501) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw3,pw37,![pw49,pw50,pw51,pw52]⟩

private def gap4Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap5Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap5 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw53 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.1)

private def pw54 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (HlawkaLower.criticalCornerPowers.2.2.1.1)

private def shift_00011 : Fin 3 → ℚ := ![(963627/8388608:ℚ), (696287/4194304:ℚ), (-4791929/8388608:ℚ)]

private def mixed_00011 : ℚ := (-14753/131072:ℚ)

private def form_00011 : CornerBilinear := cornerBilinearOf 0 shift_00011 mixed_00011

private theorem check_00011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011) (cross:=mixed_00011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011) (ps:=profiles) box_00011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt8 pt3 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw33,pw53,pw17,pw54] (by decide +kernel) (gx:=gap4Cap) (gy:=gap5Cap)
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

private def pw55 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.1)

private def pw56 := cornerPower qLo qHi (2668387/33554432:ℚ) (180855627135,180855627143) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (34125667/33554432:ℚ) (10271166453712,10271166453717) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (32983197/33554432:ℚ) (9731520641238,9731520641243) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw0,pw55,![pw56,pw57,pw58,pw56]⟩

private def pw59 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.1)

private def pw60 := cornerPower qLo qHi (2682127/33554432:ℚ) (182333857236,182333857244) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (32042255/33554432:ℚ) (9295189378408,9295189378415) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (30872305/33554432:ℚ) (8763038758809,8763038758820) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (1512177/33554432:ℚ) (73520265560,73520265566) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw59,pw37,![pw60,pw61,pw62,pw63]⟩

private def pw64 := cornerPower qLo qHi (1064519/8388608:ℚ) (379335330610,379335330621) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (7880263/8388608:ℚ) (9056691089089,9056691089098) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (7848377/8388608:ℚ) (8998677022575,8998677022584) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (15943/8388608:ℚ) (486549544,486549547) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw59,pw55,![pw64,pw65,pw66,pw67]⟩

private def gap6Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-7/8:ℚ) pw17.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw68 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.1)

private def gap7Cap : ℚ := 4*(pw68.cert.values.hi)

private theorem gap7 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_uniform pw68 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw69 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.1)

private def pw70 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.1)

private def pw71 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (HlawkaLower.criticalCornerPowers.2.1.2.1)

private def shift_001000000 : Fin 3 → ℚ := ![(767307/4194304:ℚ), (522029/2097152:ℚ), (-629335/1048576:ℚ)]

private def mixed_001000000 : ℚ := (-7283/65536:ℚ)

private def form_001000000 : CornerBilinear := cornerBilinearOf 0 shift_001000000 mixed_001000000

private theorem check_001000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000000) (cross:=mixed_001000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000000) (ps:=profiles) box_001000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt10 pt11 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw69,pw70,pw71] (by decide +kernel) (gx:=gap6Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_001000001 : RayRectangle := box_00100000.half true true

private def box_0010000010 : RayRectangle := box_001000001.half false false

private theorem check_0010000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000010 :=
  adaptiveCornerCheck_omitted (r:=box_0010000010) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(123456790122,123456790128),
    (0,0),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010000011 : RayRectangle := box_001000001.half false true

private def pw72 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw73 := cornerPower qLo qHi (864829/8388608:ℚ) (272912198471,272912198481) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (8204861/8388608:ℚ) (9655055290119,9655055290124) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (8048067/8388608:ℚ) (9364257390081,9364257390088) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (340541/8388608:ℚ) (62300595685,62300595690) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw72,pw55,![pw73,pw74,pw75,pw76]⟩

private def pw77 := cornerPower qLo qHi (5154349/33554432:ℚ) (513466881506,513466881519) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (32417325/33554432:ℚ) (9468230143286,9468230143293) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (32594387/33554432:ℚ) (9550327411398,9550327411404) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (3057197/33554432:ℚ) (224369110017,224369110025) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw72,pw31,![pw77,pw78,pw79,pw80]⟩

private def pw81 := cornerPower qLo qHi (5993635/33554432:ℚ) (652159141033,652159141048) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (31159459/33554432:ℚ) (8892576973615,8892576973625) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (31755101/33554432:ℚ) (9163506966577,9163506966586) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (1799331/33554432:ℚ) (96846761696,96846761702) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw59,pw31,![pw81,pw82,pw83,pw84]⟩

private def gap8Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-7/8:ℚ) pw17.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw85 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.1)

private def gap9Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw85.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw85 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw86 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (HlawkaLower.criticalCornerPowers.2.1.1)

private def shift_0010000011 : Fin 3 → ℚ := ![(3639423/16777216:ℚ), (145171/524288:ℚ), (-1254347/1048576:ℚ)]

private def mixed_0010000011 : ℚ := (-20263/32768:ℚ)

private def form_0010000011 : CornerBilinear := cornerBilinearOf 0 shift_0010000011 mixed_0010000011

private theorem check_0010000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010000011) (cross:=mixed_0010000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010000011) (ps:=profiles) box_0010000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt14 pt12 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw86,pw70,pw70,pw71] (by decide +kernel) (gx:=gap8Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_001000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000001 :=
  adaptiveCornerCheck_split box_001000001 false check_0010000010 check_0010000011

private theorem check_00100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000 :=
  adaptiveCornerCheck_split box_00100000 true check_001000000 check_001000001

private def box_00100001 : RayRectangle := box_0010000.half false true

private def pw87 := cornerPower qLo qHi (969943/4194304:ℚ) (981975483928,981975483946) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (3591383/4194304:ℚ) (7819453634579,7819453634595) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (3748649/4194304:ℚ) (8369073910120,8369073910134) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (78633/4194304:ℚ) (18309753353,18309753357) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw22,pw31,![pw87,pw88,pw89,pw90]⟩

private def gap10Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw32.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap11Cap : ℚ := 4*(pw55.cert.values.hi)

private theorem gap11 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_uniform pw55 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw91 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_00100001 : Fin 3 → ℚ := ![(2378601/16777216:ℚ), (52921/262144:ℚ), (-1859231/2097152:ℚ)]

private def mixed_00100001 : ℚ := (-92125/262144:ℚ)

private def form_00100001 : CornerBilinear := cornerBilinearOf 0 shift_00100001 mixed_00100001

private theorem check_00100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100001) (cross:=mixed_00100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100001) (ps:=profiles) box_00100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt15 pt8 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw33,pw47,pw47,pw91] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private theorem check_0010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000 :=
  adaptiveCornerCheck_split box_0010000 false check_00100000 check_00100001

private def box_0010001 : RayRectangle := box_001000.half true true

private def box_00100010 : RayRectangle := box_0010001.half false false

private def box_001000100 : RayRectangle := box_00100010.half false false

private theorem check_001000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000100 :=
  adaptiveCornerCheck_omitted (r:=box_001000100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(527515193131,527515193144),
    (1975308641971,1975308642033),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001000101 : RayRectangle := box_00100010.half false true

private def pw92 := cornerPower qLo qHi (8662671/33554432:ℚ) (1169194088161,1169194088181) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (31731343/33554432:ℚ) (9152643159834,9152643159843) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (33280369/33554432:ℚ) (9870854404232,9870854404236) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (6565519/33554432:ℚ) (753502076294,753502076310) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw72,pw13,![pw92,pw93,pw94,pw95]⟩

private def pw96 := cornerPower qLo qHi (9537557/33554432:ℚ) (1361804563871,1361804563892) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (30509077/33554432:ℚ) (8600189993479,8600189993491) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (32405483/33554432:ℚ) (9462748771339,9462748771345) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (5343253/33554432:ℚ) (543611254315,543611254328) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw59,pw13,![pw96,pw97,pw98,pw99]⟩

private def gap12Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw91.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw91 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw100 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_001000101 : Fin 3 → ℚ := ![(3075899/16777216:ℚ), (122445/524288:ℚ), (-972585/1048576:ℚ)]

private def mixed_001000101 : ℚ := (-2225/8192:ℚ)

private def form_001000101 : CornerBilinear := cornerBilinearOf 0 shift_001000101 mixed_001000101

private theorem check_001000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000101) (cross:=mixed_001000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000101) (ps:=profiles) box_001000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt17 pt15 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw48,pw47,pw70,pw100] (by decide +kernel) (gx:=gap8Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private theorem check_00100010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100010 :=
  adaptiveCornerCheck_split box_00100010 false check_001000100 check_001000101

private def box_00100011 : RayRectangle := box_0010001.half false true

private def pw101 := cornerPower qLo qHi (707113/2097152:ℚ) (1785147399504,1785147399528) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (1755689/2097152:ℚ) (7545168028247,7545168028265) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (1914327/2097152:ℚ) (8653935172701,8653935172713) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (182825/2097152:ℚ) (209210138011,209210138019) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw22,pw13,![pw101,pw102,pw103,pw104]⟩

private def pw105 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw106 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.1)

private def shift_00100011 : Fin 3 → ℚ := ![(1019267/8388608:ℚ), (341585/2097152:ℚ), (-379791/524288:ℚ)]

private def mixed_00100011 : ℚ := (-5171/131072:ℚ)

private def form_00100011 : CornerBilinear := cornerBilinearOf 0 shift_00100011 mixed_00100011

private theorem check_00100011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100011) (cross:=mixed_00100011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100011) (ps:=profiles) box_00100011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt18 pt16 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw105,pw106,pw47,pw86] (by decide +kernel) (gx:=gap10Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private theorem check_0010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001 :=
  adaptiveCornerCheck_split box_0010001 false check_00100010 check_00100011

private theorem check_001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000 :=
  adaptiveCornerCheck_split box_001000 true check_0010000 check_0010001

private def box_001001 : RayRectangle := box_00100.half true true

private def box_0010010 : RayRectangle := box_001001.half false false

private def box_00100100 : RayRectangle := box_0010010.half true false

private theorem check_00100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100100 :=
  adaptiveCornerCheck_omitted (r:=box_00100100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(1582545579396,1582545579418),
    (4444444444440,4444444444509),
    (5634096291049,5634096291111)⟩,⟨(1111111111109,1111111111128),
    (2962962962958,2962962963027),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00100101 : RayRectangle := box_0010010.half true true

private theorem check_00100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100101 :=
  adaptiveCornerCheck_omitted (r:=box_00100101) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010010 :=
  adaptiveCornerCheck_split box_0010010 true check_00100100 check_00100101

private def box_0010011 : RayRectangle := box_001001.half false true

private def box_00100110 : RayRectangle := box_0010011.half true false

private def pw107 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.1)

private def pw108 := cornerPower qLo qHi (13164783/33554432:ℚ) (2269720505962,2269720505988) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (29941999/33554432:ℚ) (8348209349936,8348209349949) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (32972561/33554432:ℚ) (9726547345160,9726547345165) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (8970479/33554432:ℚ) (1235721736629,1235721736650) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw59,pw107,![pw108,pw109,pw110,pw111]⟩

private def pw112 := cornerPower qLo qHi (14983933/33554432:ℚ) (2786547687788,2786547687815) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (27566845/33554432:ℚ) (7323237514739,7323237514757) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (31153411/33554432:ℚ) (8889841428749,8889841428759) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (6595325/33554432:ℚ) (758931003171,758931003188) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw22,pw107,![pw112,pw113,pw114,pw115]⟩

private def gap13Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw33.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw33 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw116 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.1)

private def pw117 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def shift_00100110 : Fin 3 → ℚ := ![(665235/4194304:ℚ), (406699/2097152:ℚ), (-1830367/2097152:ℚ)]

private def mixed_00100110 : ℚ := (-42899/262144:ℚ)

private def form_00100110 : CornerBilinear := cornerBilinearOf 0 shift_00100110 mixed_00100110

private theorem check_00100110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100110) (cross:=mixed_00100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100110) (ps:=profiles) box_00100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt20 pt19 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw116,pw106,pw70,pw117] (by decide +kernel) (gx:=gap10Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_00100111 : RayRectangle := box_0010011.half true true

private theorem check_00100111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100111 :=
  adaptiveCornerCheck_omitted (r:=box_00100111) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(1111111111109,1111111111128),
    (2962962962958,2962962963027),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010011 :=
  adaptiveCornerCheck_split box_0010011 true check_00100110 check_00100111

private theorem check_001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001 :=
  adaptiveCornerCheck_split box_001001 false check_0010010 check_0010011

private theorem check_00100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100 :=
  adaptiveCornerCheck_split box_00100 true check_001000 check_001001

private def box_00101 : RayRectangle := box_0010.half false true

private def box_001010 : RayRectangle := box_00101.half true false

private def pw118 := cornerPower qLo qHi (15051705/33554432:ℚ) (2806550162734,2806550162761) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (23440313/33554432:ℚ) (5663491630823,5663491630848) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (26891335/33554432:ℚ) (7040858594478,7040858594497) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (1725511/33554432:ℚ) (90625279222,90625279228) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw118,pw119,pw120,pw121]⟩

private def gap14Cap : ℚ := 4*(pw31.cert.values.hi)

private theorem gap14 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_uniform pw31 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_001010 : Fin 3 → ℚ := ![(963627/8388608:ℚ), (696287/4194304:ℚ), (-3483233/4194304:ℚ)]

private def mixed_001010 : ℚ := (-29985/131072:ℚ)

private def form_001010 : CornerBilinear := cornerBilinearOf 0 shift_001010 mixed_001010

private theorem check_001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001010) (cross:=mixed_001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001010) (ps:=profiles) box_001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt19 pt9 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw116,pw36,pw106,pw117] (by decide +kernel) (gx:=gap4Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_001011 : RayRectangle := box_00101.half true true

private def pw122 := cornerPower qLo qHi (18699859/33554432:ℚ) (3958764794183,3958764794211) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (27088467/33554432:ℚ) (7122840613186,7122840613206) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (31631789/33554432:ℚ) (9107171908666,9107171908675) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (10311251/33554432:ℚ) (1541005332224,1541005332246) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw22,pw3,![pw122,pw123,pw124,pw125]⟩

private def pw126 := cornerPower qLo qHi (22481015/33554432:ℚ) (5300552862681,5300552862706) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (27850633/33554432:ℚ) (7443086097556,7443086097574) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (5703799/33554432:ℚ) (602886498261,602886498276) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw126,pw126,pw127,pw128]⟩

private def gap15Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw33.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw33 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw129 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.1)

private def pw130 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_001011 : Fin 3 → ℚ := ![(1765545/16777216:ℚ), (249833/2097152:ℚ), (-830381/1048576:ℚ)]

private def mixed_001011 : ℚ := (-43259/1048576:ℚ)

private def form_001011 : CornerBilinear := cornerBilinearOf 0 shift_001011 mixed_001011

private theorem check_001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001011) (cross:=mixed_001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001011) (ps:=profiles) box_001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt23 pt22 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw129,pw130,pw47,pw48] (by decide +kernel) (gx:=gap4Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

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

private theorem check_001100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100000 :=
  adaptiveCornerCheck_omitted (r:=box_001100000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(4017478628693,4017478628721),
    (6666666666663,6666666666715),
    (7596218781107,7596218781148)⟩,⟨(3669518874201,3669518874229),
    (6165745954114,6165745954171),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001100001 : RayRectangle := box_00110000.half true true

private theorem check_001100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100001 :=
  adaptiveCornerCheck_omitted (r:=box_001100001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(5521833861285,5521833861310),
    (7596218781107,7596218781148),
    (8451144436577,8451144436606)⟩,⟨(5129342821721,5129342821747),
    (7142184228789,7142184228836),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00110000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110000 :=
  adaptiveCornerCheck_split box_00110000 true check_001100000 check_001100001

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

private def box_00110010 : RayRectangle := box_0011001.half false false

private def pw131 := cornerPower qLo qHi (23426253/33554432:ℚ) (5658108326090,5658108326115) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (31814861/33554432:ℚ) (9190854408786,9190854408795) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (35294003/33554432:ℚ) (10834067925574,10834067925582) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw0,pw22,![pw131,pw132,pw133,pw131]⟩

private def pw134 := cornerPower qLo qHi (30972173/33554432:ℚ) (8808010690888,8808010690898) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (36136691/33554432:ℚ) (11246914667790,11246914667802) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw134,pw134,pw135,pw134]⟩

private def pw136 := cornerPower qLo qHi (24337155/33554432:ℚ) (6010758759690,6010758759714) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (30628611/33554432:ℚ) (8653657082590,8653657082601) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (34383101/33554432:ℚ) (10394244243461,10394244243467) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (22240003/33554432:ℚ) (5210769272938,5210769272964) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw72,pw22,![pw136,pw137,pw138,pw139]⟩

private def pw140 := cornerPower qLo qHi (7980551/8388608:ℚ) (9240052328555,9240052328562) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (7456263/8388608:ℚ) (8296588643918,8296588643931) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (8796665/8388608:ℚ) (10781888812335,10781888812343) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw72,pw0,![pw140,pw141,pw142,pw141]⟩

private def gap16Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-15/16:ℚ) pw106.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw106 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap17Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw32.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00110010 : Fin 3 → ℚ := ![(3292483/16777216:ℚ), (255061/1048576:ℚ), (-248605/262144:ℚ)]

private def mixed_00110010 : ℚ := (-39129/262144:ℚ)

private def form_00110010 : CornerBilinear := cornerBilinearOf 0 shift_00110010 mixed_00110010

private theorem check_00110010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110010) (cross:=mixed_00110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110010) (ps:=profiles) box_00110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt26 pt27 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw47,pw47,pw18,pw106] (by decide +kernel) (gx:=gap16Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_00110011 : RayRectangle := box_0011001.half false true

private theorem check_00110011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110011 :=
  adaptiveCornerCheck_omitted (r:=box_00110011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(6762016379352,6762016379372),
    (7596218781107,7596218781148),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0011001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011001 :=
  adaptiveCornerCheck_split box_0011001 false check_00110010 check_00110011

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

private def pw143 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw144 := cornerPower qLo qHi (10288899/16777216:ℚ) (4607142452817,4607142452844) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (12386051/16777216:ℚ) (6181907410649,6181907410672) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (14876925/16777216:ℚ) (8265217808705,8265217808718) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (3997443/16777216:ℚ) (1029596928118,1029596928137) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw143,pw3,![pw144,pw145,pw146,pw147]⟩

private def pw148 := cornerPower qLo qHi (8953299/8388608:ℚ) (11087755534040,11087755534051) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (5807571/8388608:ℚ) (5583272481353,5583272481378) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (7823917/8388608:ℚ) (8954267303593,8954267303602) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw143,pw0,![pw148,pw149,pw150,pw149]⟩

private def pw151 := cornerPower qLo qHi (37802101/33554432:ℚ) (12079452282480,12079452282499) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (21024885/33554432:ℚ) (4766798969238,4766798969265) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (29306763/33554432:ℚ) (8069240728801,8069240728816) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw151,pw152,pw153,pw152]⟩

private def gap18Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap19Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw154 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.1)

private def shift_001111 : Fin 3 → ℚ := ![(2347171/16777216:ℚ), (279623/2097152:ℚ), (-3637615/4194304:ℚ)]

private def mixed_001111 : ℚ := (-10711/131072:ℚ)

private def form_001111 : CornerBilinear := cornerBilinearOf 0 shift_001111 mixed_001111

private theorem check_001111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111) (cross:=mixed_001111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111) (ps:=profiles) box_001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt30 pt24 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw35,pw32,pw106,pw154] (by decide +kernel) (gx:=gap18Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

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

private def pw155 := cornerPower qLo qHi (12778123/33554432:ℚ) (2164972785432,2164972785458) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (20776309/33554432:ℚ) (4677783695625,4677783695652) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (46332555/33554432:ℚ) (16676729058549,16676729058609) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw37,pw0,![pw155,pw156,pw155,pw157]⟩

private def pw158 := cornerPower qLo qHi (238909/524288:ℚ) (2877352100430,2877352100457) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (285379/524288:ℚ) (3813602948094,3813602948122) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw37,pw37,![pw158,pw158,pw159,pw159]⟩

private def gap20Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap20 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw160 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw161 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.1)

private def pw162 := cornerPower (2-qHi) (2-qLo) (32/45:ℚ) (8680575036273,8680575036307) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.1)

private def shift_010 : Fin 3 → ℚ := ![(23235/262144:ℚ), (119045/1048576:ℚ), (-11291083/16777216:ℚ)]

private def mixed_010 : ℚ := (-402195/4194304:ℚ)

private def form_010 : CornerBilinear := cornerBilinearOf 0 shift_010 mixed_010

private theorem check_010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010) (cross:=mixed_010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010) (ps:=profiles) box_010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt9 pt32 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw160,pw106,pw161,pw162] (by decide +kernel) (gx:=gap5Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def pw163 := cornerPower qLo qHi (11505763/33554432:ℚ) (1833389753594,1833389753618) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (19894371/33554432:ℚ) (4366991251488,4366991251515) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (22048669/33554432:ℚ) (5139895971780,5139895971806) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (13660061/33554432:ℚ) (2406542246499,2406542246525) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw13,pw37,![pw163,pw164,pw165,pw166]⟩

private def pw167 := cornerPower qLo qHi (6591601/8388608:ℚ) (6824267279244,6824267279265) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (4494449/8388608:ℚ) (3719237009269,3719237009297) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (5991311/8388608:ℚ) (5865825555685,5865825555709) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (300145/8388608:ℚ) (51000632197,51000632201) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw167,pw168,pw169,pw170]⟩

private def gap21Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap21 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw171 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.1)

private def shift_01100 : Fin 3 → ℚ := ![(809809/8388608:ℚ), (542469/4194304:ℚ), (-6705587/8388608:ℚ)]

private def mixed_01100 : ℚ := (-116777/1048576:ℚ)

private def form_01100 : CornerBilinear := cornerBilinearOf 0 shift_01100 mixed_01100

private theorem check_01100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100) (cross:=mixed_01100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100) (ps:=profiles) box_01100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt24 pt34 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw32,pw130,pw171] (by decide +kernel) (gx:=gap2Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_01101 : RayRectangle := box_0110.half true true

private def pw172 := cornerPower qLo qHi (5231617/4194304:ℚ) (14194445143819,14194445143855) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (2085889/4194304:ℚ) (3305003848620,3305003848647) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (3156991/4194304:ℚ) (6374365003122,6374365003145) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw172,pw173,pw174,pw173]⟩

private def pw175 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.1)

private def shift_01101 : Fin 3 → ℚ := ![(2177401/16777216:ℚ), (474361/4194304:ℚ), (-3631685/4194304:ℚ)]

private def mixed_01101 : ℚ := (-82723/1048576:ℚ)

private def form_01101 : CornerBilinear := cornerBilinearOf 0 shift_01101 mixed_01101

private theorem check_01101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101) (cross:=mixed_01101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101) (ps:=profiles) box_01101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt31 pt35 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw175,pw129,pw17,pw54] (by decide +kernel) (gx:=gap2Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private theorem check_0110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_split box_0110 true check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half false true

private def pw176 := cornerPower qLo qHi (46018333/33554432:ℚ) (16497826282090,16497826282149) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (12463901/33554432:ℚ) (2081201477146,2081201477171) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (21090531/33554432:ℚ) (4790410096371,4790410096398) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw37,pw0,![pw176,pw177,pw178,pw177]⟩

private def gap22Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap22 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw179 := cornerPower (2-qHi) (2-qLo) (8/11:ℚ) (8761918193088,8761918193121) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw180 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.1)

private def shift_0111 : Fin 3 → ℚ := ![(23235/262144:ℚ), (409891/4194304:ℚ), (-13950941/16777216:ℚ)]

private def mixed_0111 : ℚ := (-47623/524288:ℚ)

private def form_0111 : CornerBilinear := cornerBilinearOf 0 shift_0111 mixed_0111

private theorem check_0111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111) (cross:=mixed_0111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111) (ps:=profiles) box_0111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt36 pt33 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw179,pw160,pw161,pw180] (by decide +kernel) (gx:=gap3Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private theorem check_011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 false check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 true check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def pw181 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw182 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pt38 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw181,pw181,pw181,pw182]⟩

private def pw183 := cornerPower qLo qHi (8222183/4194304:ℚ) (29062147577618,29062147577829) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (166425/4194304:ℚ) (60085271892,60085271897) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw183,pw184,pw184,pw184]⟩

private def gap23Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap23 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw185 := cornerPower (2-qHi) (2-qLo) (32/63:ℚ) (7549181744902,7549181744960) (by decide +kernel)

private def pw186 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.1)

private def pw187 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_1 : Fin 3 → ℚ := ![(157111/16777216:ℚ), (991173/33554432:ℚ), (-3155253/4194304:ℚ)]

private def mixed_1 : ℚ := (-6955003/33554432:ℚ)

private def form_1 : CornerBilinear := cornerBilinearOf 0 shift_1 mixed_1

private theorem check_1 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1) (cross:=mixed_1)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1) (ps:=profiles) box_1 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt37 pt38 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw185,pw186,pw54,pw187] (by decide +kernel) (gx:=gap22Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private theorem check_root : AdaptiveCornerCheck 0 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 6 → Fin 4 → ℚ := ![![(367/3960:ℚ), (2779/6336:ℚ), (14849/31680:ℚ), (0:ℚ)], ![(367/4000:ℚ), (2779/6400:ℚ), (14849/32000:ℚ), (1/100:ℚ)], ![(367/3960:ℚ), (619/1440:ℚ), (2521/5280:ℚ), (0:ℚ)], ![(367/4000:ℚ), (6809/16000:ℚ), (7563/16000:ℚ), (1/100:ℚ)], ![(2659/31680:ℚ), (2779/6336:ℚ), (2521/5280:ℚ), (0:ℚ)], ![(2659/32000:ℚ), (2779/6400:ℚ), (7563/16000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(14849/31680:ℚ), (2779/6336:ℚ), (367/3960:ℚ)], ![(3869095301/8388608000:ℚ), (29361945/67108864:ℚ), (424634787/4194304000:ℚ)], ![(2521/5280:ℚ), (619/1440:ℚ), (367/3960:ℚ)], ![(1970854597/4194304000:ℚ), (3597629237/8388608000:ℚ), (849269569/8388608000:ℚ)], ![(2521/5280:ℚ), (2779/6336:ℚ), (2659/31680:ℚ)], ![(3941709189/8388608000:ℚ), (29361945/67108864:ℚ), (388327843/4194304000:ℚ)]]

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


end HlawkaExplicitHighZeroBox10100010Ray0
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    (let z : Fin 3 → ℝ := ![x, 1, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(59/660:ℚ), (1181/2640:ℚ), (1223/2640:ℚ), (0:ℚ)], ![(177/2000:ℚ), (3543/8000:ℚ), (3669/8000:ℚ), (1/100:ℚ)], ![(607/7920:ℚ), (911/1980:ℚ), (1223/2640:ℚ), (0:ℚ)], ![(607/8000:ℚ), (911/2000:ℚ), (3669/8000:ℚ), (1/100:ℚ)], ![(79/990:ℚ), (1181/2640:ℚ), (749/1584:ℚ), (0:ℚ)], ![(79/1000:ℚ), (3543/8000:ℚ), (749/1600:ℚ), (1/100:ℚ)], ![(607/7920:ℚ), (223/495:ℚ), (749/1584:ℚ), (0:ℚ)], ![(607/8000:ℚ), (223/500:ℚ), (749/1600:ℚ), (1/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(1223/2640:ℚ), (1181/2640:ℚ), (59/660:ℚ)], ![(959314121/2097152000:ℚ), (1863544699/4194304000:ℚ), (412131059/4194304000:ℚ)], ![(1223/2640:ℚ), (911/1980:ℚ), (607/7920:ℚ)], ![(959179381/2097152000:ℚ), (3833441279/8388608000:ℚ), (718449197/8388608000:ℚ)], ![(749/1584:ℚ), (1181/2640:ℚ), (79/990:ℚ)], ![(195780809/419430400:ℚ), (3728410983/8388608000:ℚ), (744580837/8388608000:ℚ)], ![(749/1584:ℚ), (223/495:ℚ), (607/7920:ℚ)], ![(78339883/167772160:ℚ), (3753153393/8388608000:ℚ), (718460457/8388608000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) ∧
    (let z : Fin 3 → ℝ := ![x, 1, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 6 → Fin 4 → ℚ := ![![(41/288:ℚ), (2987/7920:ℚ), (2537/5280:ℚ), (0:ℚ)], ![(451/3200:ℚ), (2987/8000:ℚ), (7611/16000:ℚ), (1/100:ℚ)], ![(41/288:ℚ), (11719/31680:ℚ), (15451/31680:ℚ), (0:ℚ)], ![(451/3200:ℚ), (11719/32000:ℚ), (15451/32000:ℚ), (1/100:ℚ)], ![(1427/10560:ℚ), (2987/7920:ℚ), (15451/31680:ℚ), (0:ℚ)], ![(4281/32000:ℚ), (2987/8000:ℚ), (15451/32000:ℚ), (1/100:ℚ)]]
      let A : Fin 6 → Fin 3 → ℚ := ![![(2537/5280:ℚ), (2987/7920:ℚ), (41/288:ℚ)], ![(3941827953/8388608000:ℚ), (797565953/2097152000:ℚ), (251303247/1677721600:ℚ)], ![(15451/31680:ℚ), (11719/31680:ℚ), (41/288:ℚ)], ![(2002933437/4194304000:ℚ), (3126155031/8388608000:ℚ), (251317219/1677721600:ℚ)], ![(15451/31680:ℚ), (2987/7920:ℚ), (1427/10560:ℚ)], ![(2004147747/4194304000:ℚ), (1591162461/4194304000:ℚ), (4679639/32768000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 6,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) ∧
    (let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 6 → Fin 4 → ℚ := ![![(367/3960:ℚ), (2779/6336:ℚ), (14849/31680:ℚ), (0:ℚ)], ![(367/4000:ℚ), (2779/6400:ℚ), (14849/32000:ℚ), (1/100:ℚ)], ![(367/3960:ℚ), (619/1440:ℚ), (2521/5280:ℚ), (0:ℚ)], ![(367/4000:ℚ), (6809/16000:ℚ), (7563/16000:ℚ), (1/100:ℚ)], ![(2659/31680:ℚ), (2779/6336:ℚ), (2521/5280:ℚ), (0:ℚ)], ![(2659/32000:ℚ), (2779/6400:ℚ), (7563/16000:ℚ), (1/100:ℚ)]]
      let A : Fin 6 → Fin 3 → ℚ := ![![(14849/31680:ℚ), (2779/6336:ℚ), (367/3960:ℚ)], ![(3869095301/8388608000:ℚ), (29361945/67108864:ℚ), (424634787/4194304000:ℚ)], ![(2521/5280:ℚ), (619/1440:ℚ), (367/3960:ℚ)], ![(1970854597/4194304000:ℚ), (3597629237/8388608000:ℚ), (849269569/8388608000:ℚ)], ![(2521/5280:ℚ), (2779/6336:ℚ), (2659/31680:ℚ)], ![(3941709189/8388608000:ℚ), (29361945/67108864:ℚ), (388327843/4194304000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 6,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) := by
  intro x y hx hy
  refine ⟨?_,?_,?_⟩
  · obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox10101011Ray1.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj
  · obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox11001000Ray1.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj
  · obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox10100010Ray0.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj

#print axioms solution

