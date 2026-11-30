-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p23
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:44:49.220464+00:00
-- url     : https://prove2.me/submissions/49b213f5-f4f1-49fe-81c7-87ad544fbf7a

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

namespace HlawkaExplicitHighZeroBox1001110Ray0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(247/1980:ℚ), (1063/2640:ℚ), (3743/7920:ℚ), (0:ℚ)],![(3743/7920:ℚ), (1063/2640:ℚ), (247/1980:ℚ)]⟩,
  ⟨![(247/2000:ℚ), (3189/8000:ℚ), (3743/8000:ℚ), (1/100:ℚ)],![(972356107/2097152000:ℚ), (1692397807/4194304000:ℚ), (557193979/4194304000:ℚ)]⟩,
  ⟨![(811/7920:ℚ), (17/40:ℚ), (3743/7920:ℚ), (0:ℚ)],![(3743/7920:ℚ), (17/40:ℚ), (811/7920:ℚ)]⟩,
  ⟨![(811/8000:ℚ), (1683/4000:ℚ), (3743/8000:ℚ), (1/100:ℚ)],![(3888204883/8388608000:ℚ), (1785534403/4194304000:ℚ), (929334311/8388608000:ℚ)]⟩,
  ⟨![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)]⟩,
  ⟨![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(3980731979/8388608000:ℚ), (3385984359/8388608000:ℚ), (510945831/4194304000:ℚ)]⟩,
  ⟨![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)]⟩,
  ⟨![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(3980644919/8388608000:ℚ), (347862877/838860800:ℚ), (929334311/8388608000:ℚ)]⟩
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

private def pw1 := cornerPower qLo qHi (25072671/33554432:ℚ) (6301212435595,6301212435617) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (42036193/33554432:ℚ) (14293079348239,14293079348276) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw1,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (HlawkaLower.criticalCornerPowers.1.1)

private def pw4 := cornerPower qLo qHi (5230655/16777216:ℚ) (1576700939095,1576700939118) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (19935169/16777216:ℚ) (13143581795466,13143581795494) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (13619263/16777216:ℚ) (7185480705106,7185480705125) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (9148155/16777216:ℚ) (3824216421320,3824216421348) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (16017669/16777216:ℚ) (9292009251035,9292009251043) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (17536763/16777216:ℚ) (10726995409549,10726995409557) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw8,pw7,pw9]⟩

private def pw10 := cornerPower qLo qHi (4017679/33554432:ℚ) (345956691549,345956691560) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (29536753/33554432:ℚ) (8169838273452,8169838273466) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (20794895/33554432:ℚ) (4684417921704,4684417921731) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw12,pw12]⟩

private def pw13 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (HlawkaLower.criticalCornerPowers.1.2.2.2.1)

private def pw14 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.1)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw16 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.1)

private def pw17 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw18 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.1)

private def shift_0000 : Fin 3 → ℚ := ![(405363/16777216:ℚ), (2277707/8388608:ℚ), (-5557293/8388608:ℚ)]

private def mixed_0000 : ℚ := (166365/2097152:ℚ)

private def form_0000 : CornerBilinear := cornerBilinearOf 0 shift_0000 mixed_0000

private theorem check_0000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000) (cross:=mixed_0000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000) (ps:=profiles) box_0000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw16,pw17,pw18] (by decide +kernel) (gx:=gap0Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_0001 : RayRectangle := box_000.half true true

private def pw19 := cornerPower qLo qHi (0:ℚ) (0,0) (HlawkaLower.criticalCornerPowers.1.2.2.1)

private def pw20 := cornerPower qLo qHi (921057/16777216:ℚ) (100521820367,100521820373) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (17698273/16777216:ℚ) (10884000550071,10884000550081) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (15856159/16777216:ℚ) (9143947039067,9143947039075) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw19,![pw20,pw21,pw22,pw20]⟩

private def pw23 := cornerPower qLo qHi (4175531/16777216:ℚ) (1103239185187,1103239185207) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (12564139/16777216:ℚ) (6323376709813,6323376709836) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (12601685/16777216:ℚ) (6353353025688,6353353025711) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (4213077/16777216:ℚ) (1119003674312,1119003674331) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw19,![pw23,pw24,pw25,pw26]⟩

private def gap1Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw27 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (HlawkaLower.criticalCornerPowers.2.1.2.2.1)

private def pw28 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.1)

private def pw29 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.1)

private def pw30 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.1)

private def shift_0001 : Fin 3 → ℚ := ![(958603/8388608:ℚ), (469915/2097152:ℚ), (-2022725/4194304:ℚ)]

private def mixed_0001 : ℚ := (-65317/4194304:ℚ)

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

private def box_00100 : RayRectangle := box_0010.half true false

private def box_001000 : RayRectangle := box_00100.half false false

private def box_0010000 : RayRectangle := box_001000.half true false

private def box_00100000 : RayRectangle := box_0010000.half false false

private def box_001000000 : RayRectangle := box_00100000.half true false

private def pw31 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.1)

private def pw32 := cornerPower qLo qHi (1709079/16777216:ℚ) (267783708162,267783708171) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (17437719/16777216:ℚ) (10631131029128,10631131029136) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (16116713/16777216:ℚ) (9383240062916,9383240062923) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw0,pw31,![pw32,pw33,pw34,pw32]⟩

private def pw35 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.1)

private def pw36 := cornerPower qLo qHi (840493/8388608:ℚ) (260840801156,260840801165) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (8180525/8388608:ℚ) (9609705565850,9609705565856) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (7548115/8388608:ℚ) (8459160460111,8459160460123) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (208083/8388608:ℚ) (28537552492,28537552496) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw35,pw19,![pw36,pw37,pw38,pw39]⟩

private def pw40 := cornerPower qLo qHi (4909873/33554432:ℚ) (475405368564,475405368577) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (32172849/33554432:ℚ) (9355305989650,9355305989657) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (30741711/33554432:ℚ) (8704358783852,8704358783863) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (715569/33554432:ℚ) (22458034381,22458034385) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw35,pw31,![pw40,pw41,pw42,pw43]⟩

private def pw44 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap2Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-7/8:ℚ) pw44.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw45 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.1)

private def gap3Cap : ℚ := 4*(pw45.cert.values.hi)

private theorem gap3 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_uniform pw45 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw46 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (HlawkaLower.criticalCornerPowers.2.2.1.2.1)

private def pw47 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_001000000 : Fin 3 → ℚ := ![(1388119/8388608:ℚ), (288647/1048576:ℚ), (-75581/262144:ℚ)]

private def mixed_001000000 : ℚ := (28143/131072:ℚ)

private def form_001000000 : CornerBilinear := cornerBilinearOf 0 shift_001000000 mixed_001000000

private theorem check_001000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000000) (cross:=mixed_001000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000000) (ps:=profiles) box_001000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt6 pt7 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw46,pw18,pw29,pw47] (by decide +kernel) (gx:=gap2Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_001000001 : RayRectangle := box_00100000.half true true

private def pw48 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.1)

private def pw49 := cornerPower qLo qHi (5069681/33554432:ℚ) (500162933405,500162933418) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (34429809/33554432:ℚ) (10416633033649,10416633033654) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (32679055/33554432:ℚ) (9589677294820,9589677294825) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw0,pw48,![pw49,pw50,pw51,pw49]⟩

private def pw52 := cornerPower qLo qHi (6558313/33554432:ℚ) (752191720655,752191720671) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (31724137/33554432:ℚ) (9149349016606,9149349016614) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (31190423/33554432:ℚ) (8906587032647,8906587032657) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (2364009/33554432:ℚ) (149266891559,149266891566) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw35,pw48,![pw52,pw53,pw54,pw55]⟩

private def pw56 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.1)

private def gap4Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw56.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw56 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw57 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def pw58 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.1)

private def shift_001000001 : Fin 3 → ℚ := ![(3052197/16777216:ℚ), (301177/1048576:ℚ), (-578283/1048576:ℚ)]

private def mixed_001000001 : ℚ := (3083/131072:ℚ)

private def form_001000001 : CornerBilinear := cornerBilinearOf 0 shift_001000001 mixed_001000001

private theorem check_001000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000001) (cross:=mixed_001000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000001) (ps:=profiles) box_001000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt9 pt8 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw57,pw18,pw58,pw46] (by decide +kernel) (gx:=gap2Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private theorem check_00100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000 :=
  adaptiveCornerCheck_split box_00100000 true check_001000000 check_001000001

private def box_00100001 : RayRectangle := box_0010000.half false true

private def pw59 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw60 := cornerPower qLo qHi (2493083/16777216:ℚ) (487166865662,487166865675) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (15075995/16777216:ℚ) (8441196146312,8441196146324) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (14284133/16777216:ℚ) (7749344945603,7749344945619) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (1701221/16777216:ℚ) (265834903824,265834903833) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw59,pw19,![pw60,pw61,pw62,pw63]⟩

private def pw64 := cornerPower qLo qHi (4163091/16777216:ℚ) (1098034210972,1098034210992) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (14648851/16777216:ℚ) (8065286874465,8065286874480) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (14711277/16777216:ℚ) (8119830174414,8119830174428) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (31213/16777216:ℚ) (470373816,470373819) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw59,pw48,![pw64,pw65,pw66,pw67]⟩

private def gap5Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw15.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw15 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap6Cap : ℚ := 4*(pw31.cert.values.hi)

private theorem gap6 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_uniform pw31 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw68 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw69 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.1)

private def shift_00100001 : Fin 3 → ℚ := ![(1022943/8388608:ℚ), (236479/1048576:ℚ), (-1052457/1048576:ℚ)]

private def mixed_00100001 : ℚ := (-143675/262144:ℚ)

private def form_00100001 : CornerBilinear := cornerBilinearOf 0 shift_00100001 mixed_00100001

private theorem check_00100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100001) (cross:=mixed_00100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100001) (ps:=profiles) box_00100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt10 pt11 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw68,pw58,pw69,pw47] (by decide +kernel) (gx:=gap5Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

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

private def pw70 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw71 := cornerPower qLo qHi (2931069/16777216:ℚ) (629627451559,629627451573) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (16562557/16777216:ℚ) (9797969457316,9797969457321) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (15943299/16777216:ℚ) (9223722485349,9223722485357) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (1882493/16777216:ℚ) (312109494397,312109494407) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw70,pw48,![pw71,pw72,pw73,pw74]⟩

private def pw75 := cornerPower qLo qHi (4664799/16777216:ℚ) (1315043178392,1315043178413) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (16199135/16777216:ℚ) (9459410624324,9459410624330) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (16306721/16777216:ℚ) (9559178111679,9559178111685) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (3616223/16777216:ℚ) (878371943543,878371943561) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw70,pw13,![pw75,pw76,pw77,pw78]⟩

private def pw79 := cornerPower qLo qHi (10168685/33554432:ℚ) (1507372415173,1507372415195) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (31140205/33554432:ℚ) (8883869359398,8883869359408) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (31774355/33554432:ℚ) (9172314720637,9172314720645) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (5974381/33554432:ℚ) (648841764028,648841764043) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw35,pw13,![pw79,pw80,pw81,pw82]⟩

private def gap7Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-7/8:ℚ) pw44.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap8Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw47.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw47 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001000101 : Fin 3 → ℚ := ![(6083593/16777216:ℚ), (495313/1048576:ℚ), (-878497/524288:ℚ)]

private def mixed_001000101 : ℚ := (-2233/2048:ℚ)

private def form_001000101 : CornerBilinear := cornerBilinearOf 0 shift_001000101 mixed_001000101

private theorem check_001000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000101) (cross:=mixed_001000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000101) (ps:=profiles) box_001000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt14 pt10 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw58,pw58,pw57] (by decide +kernel) (gx:=gap7Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_00100010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100010 :=
  adaptiveCornerCheck_split box_00100010 false check_001000100 check_001000101

private def box_00100011 : RayRectangle := box_0010001.half false true

private def pw83 := cornerPower qLo qHi (5868443/16777216:ℚ) (1892103345829,1892103345853) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (14257051/16777216:ℚ) (7726071007565,7726071007582) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (15103077/16777216:ℚ) (8465242309811,8465242309823) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (1674139/16777216:ℚ) (259158852411,259158852421) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw59,pw13,![pw83,pw84,pw85,pw86]⟩

private def pw87 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw88 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (HlawkaLower.criticalCornerPowers.2.1.1)

private def shift_00100011 : Fin 3 → ℚ := ![(14129/4194304:ℚ), (129615/2097152:ℚ), (-14443/262144:ℚ)]

private def mixed_00100011 : ℚ := (49917/65536:ℚ)

private def form_00100011 : CornerBilinear := cornerBilinearOf 0 shift_00100011 mixed_00100011

private theorem check_00100011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100011) (cross:=mixed_00100011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100011) (ps:=profiles) box_00100011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt15 pt12 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw87,pw29,pw29,pw88] (by decide +kernel) (gx:=gap5Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_0010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001 :=
  adaptiveCornerCheck_split box_0010001 false check_00100010 check_00100011

private theorem check_001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000 :=
  adaptiveCornerCheck_split box_001000 true check_0010000 check_0010001

private def box_001001 : RayRectangle := box_00100.half false true

private def pw89 := cornerPower qLo qHi (15454673/33554432:ℚ) (2926569639018,2926569639046) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (23843281/33554432:ℚ) (5818581518852,5818581518876) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (26488367/33554432:ℚ) (6874367427801,6874367427822) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (1322543/33554432:ℚ) (59452978704,59452978709) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw89,pw90,pw91,pw92]⟩

private def gap9Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap10Cap : ℚ := 4*(pw48.cert.values.hi)

private theorem gap10 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_uniform pw48 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw93 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.1)

private def pw94 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw95 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def shift_001001 : Fin 3 → ℚ := ![(848181/8388608:ℚ), (25919/131072:ℚ), (-3615089/4194304:ℚ)]

private def mixed_001001 : ℚ := (-352891/1048576:ℚ)

private def form_001001 : CornerBilinear := cornerBilinearOf 0 shift_001001 mixed_001001

private theorem check_001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001001) (cross:=mixed_001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001001) (ps:=profiles) box_001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt16 pt5 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw93,pw94,pw94,pw95] (by decide +kernel) (gx:=gap9Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_00100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100 :=
  adaptiveCornerCheck_split box_00100 false check_001000 check_001001

private def box_00101 : RayRectangle := box_0010.half true true

private def box_001010 : RayRectangle := box_00101.half false false

private def box_0010100 : RayRectangle := box_001010.half false false

private def box_00101000 : RayRectangle := box_0010100.half true false

private theorem check_00101000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101000 :=
  adaptiveCornerCheck_omitted (r:=box_00101000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(1582545579396,1582545579418),
    (4444444444440,4444444444509),
    (5634096291049,5634096291111)⟩,⟨(1111111111109,1111111111128),
    (2962962962958,2962962963027),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00101001 : RayRectangle := box_0010100.half true true

private theorem check_00101001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101001 :=
  adaptiveCornerCheck_omitted (r:=box_00101001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010100 :=
  adaptiveCornerCheck_split box_0010100 true check_00101000 check_00101001

private def box_0010101 : RayRectangle := box_001010.half false true

private def pw96 := cornerPower qLo qHi (8694313/16777216:ℚ) (3527910629764,3527910629792) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (14985769/16777216:ℚ) (8361266626365,8361266626378) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (16471511/16777216:ℚ) (9712740101772,9712740101777) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (6597161/16777216:ℚ) (2277797658559,2277797658585) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw35,pw3,![pw96,pw97,pw98,pw99]⟩

private def pw100 := cornerPower qLo qHi (9585235/16777216:ℚ) (4117830480865,4117830480892) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (13779539/16777216:ℚ) (7319967478539,7319967478557) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (15580589/16777216:ℚ) (8893354543801,8893354543811) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (5390931/16777216:ℚ) (1653958219692,1653958219715) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw59,pw3,![pw100,pw101,pw102,pw103]⟩

private def gap11Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw68.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw68 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw104 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw105 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def shift_0010101 : Fin 3 → ℚ := ![(2173283/8388608:ℚ), (371297/1048576:ℚ), (-2260569/2097152:ℚ)]

private def mixed_0010101 : ℚ := (-213643/524288:ℚ)

private def form_0010101 : CornerBilinear := cornerBilinearOf 0 shift_0010101 mixed_0010101

private theorem check_0010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010101) (cross:=mixed_0010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010101) (ps:=profiles) box_0010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt18 pt16 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw104,pw69,pw58,pw105] (by decide +kernel) (gx:=gap5Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private theorem check_001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001010 :=
  adaptiveCornerCheck_split box_001010 false check_0010100 check_0010101

private def box_001011 : RayRectangle := box_00101.half false true

private def pw106 := cornerPower qLo qHi (22628681/33554432:ℚ) (5355841711700,5355841711725) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (27702967/33554432:ℚ) (7380634583555,7380634583573) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (5851465/33554432:ℚ) (627811510570,627811510585) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw106,pw106,pw107,pw108]⟩

private def pw109 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.1)

private def pw110 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_001011 : Fin 3 → ℚ := ![(541825/16777216:ℚ), (216941/4194304:ℚ), (-307569/524288:ℚ)]

private def mixed_001011 : ℚ := (32447/131072:ℚ)

private def form_001011 : CornerBilinear := cornerBilinearOf 0 shift_001011 mixed_001011

private theorem check_001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001011) (cross:=mixed_001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001011) (ps:=profiles) box_001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt19 pt17 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw109,pw44,pw69,pw110] (by decide +kernel) (gx:=gap9Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private theorem check_00101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101 :=
  adaptiveCornerCheck_split box_00101 false check_001010 check_001011

private theorem check_0010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_split box_0010 true check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private def box_001100 : RayRectangle := box_00110.half true false

private def box_0011000 : RayRectangle := box_001100.half false false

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

private def box_0011001 : RayRectangle := box_001100.half false true

private def box_00110010 : RayRectangle := box_0011001.half false false

private theorem check_00110010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110010 :=
  adaptiveCornerCheck_omitted (r:=box_00110010) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(4747636738191,4747636738218),
    (6666666666663,6666666666715),
    (8451144436577,8451144436606)⟩,⟨(3009222285514,3009222285541),
    (5064145854069,5064145854135),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00110011 : RayRectangle := box_0011001.half false true

private theorem check_00110011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110011 :=
  adaptiveCornerCheck_omitted (r:=box_00110011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6762016379352,6762016379372),
    (8856253776909,8856253776931),
    (8451144436577,8451144436606)⟩,⟨(4747636738191,4747636738218),
    (6666666666663,6666666666715),
    (8451144436577,8451144436606)⟩,⟨(2398568731244,2398568731270),
    (4444444444440,4444444444509),
    (7142184228789,7142184228836)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0011001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011001 :=
  adaptiveCornerCheck_split box_0011001 false check_00110010 check_00110011

private theorem check_001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100 :=
  adaptiveCornerCheck_split box_001100 false check_0011000 check_0011001

private def box_001101 : RayRectangle := box_00110.half true true

private def box_0011010 : RayRectangle := box_001101.half false false

private def box_00110100 : RayRectangle := box_0011010.half false false

private def box_001101000 : RayRectangle := box_00110100.half true false

private theorem check_001101000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001101000 :=
  adaptiveCornerCheck_omitted (r:=box_001101000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(7195706193738,7195706193757),
    (8451144436577,8451144436606),
    (9248618931175,9248618931191)⟩,⟨(6762016379352,6762016379372),
    (8031758343689,8031758343724),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001101001 : RayRectangle := box_00110100.half true true

private def pw111 := cornerPower qLo qHi (13998983/16777216:ℚ) (7505590117867,7505590117885) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (16096135/16777216:ℚ) (9364258312165,9364258312172) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (17458297/16777216:ℚ) (10651022266406,10651022266414) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw0,pw35,![pw111,pw112,pw113,pw111]⟩

private def pw114 := cornerPower qLo qHi (15847165/16777216:ℚ) (9135727726004,9135727726012) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (17707267/16777216:ℚ) (10892768419664,10892768419673) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw114,pw114,pw115,pw114]⟩

private def pw116 := cornerPower qLo qHi (28852975/33554432:ℚ) (7872106852193,7872106852209) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (30950127/33554432:ℚ) (8798075767602,8798075767613) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (34061585/33554432:ℚ) (10240613372562,10240613372566) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (26755823/33554432:ℚ) (6984706108764,6984706108783) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw70,pw35,![pw116,pw117,pw118,pw119]⟩

private def pw120 := cornerPower qLo qHi (32583939/33554432:ℚ) (9545475790278,9545475790284) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (30486787/33554432:ℚ) (8590233298242,8590233298254) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (34524925/33554432:ℚ) (10462280424613,10462280424619) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw70,pw0,![pw120,pw121,pw122,pw121]⟩

private def gap12Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-15/16:ℚ) pw69.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw69 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap13Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw44.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001101001 : Fin 3 → ℚ := ![(2424427/8388608:ℚ), (435767/1048576:ℚ), (-538203/524288:ℚ)]

private def mixed_001101001 : ℚ := (-4325/16384:ℚ)

private def form_001101001 : CornerBilinear := cornerBilinearOf 0 shift_001101001 mixed_001101001

private theorem check_001101001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001101001) (cross:=mixed_001101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001101001) (ps:=profiles) box_001101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt22 pt23 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw58,pw29,pw18,pw29] (by decide +kernel) (gx:=gap12Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private theorem check_00110100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110100 :=
  adaptiveCornerCheck_split box_00110100 true check_001101000 check_001101001

private def box_00110101 : RayRectangle := box_0011010.half false true

private theorem check_00110101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110101 :=
  adaptiveCornerCheck_omitted (r:=box_00110101) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(6762016379352,6762016379372),
    (7596218781107,7596218781148),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0011010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011010 :=
  adaptiveCornerCheck_split box_0011010 false check_00110100 check_00110101

private def box_0011011 : RayRectangle := box_001101.half false true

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
  adaptiveCornerCheck_split box_001101 false check_0011010 check_0011011

private theorem check_00110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_split box_00110 true check_001100 check_001101

private def box_00111 : RayRectangle := box_0011.half false true

private def box_001110 : RayRectangle := box_00111.half false false

private def box_0011100 : RayRectangle := box_001110.half true false

private def pw123 := cornerPower qLo qHi (6653755/8388608:ℚ) (6926537154193,6926537154214) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (8026309/8388608:ℚ) (9324163697956,9324163697964) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (4556603/8388608:ℚ) (3801086354131,3801086354158) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw59,pw59,![pw123,pw123,pw124,pw125]⟩

private def pw126 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw127 := cornerPower qLo qHi (5187161/8388608:ℚ) (4667915171602,4667915171629) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (6235737/8388608:ℚ) (6249618183284,6249618183306) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (7395751/8388608:ℚ) (8190123956755,8190123956769) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (2041433/8388608:ℚ) (1064686398472,1064686398491) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw126,pw3,![pw127,pw128,pw129,pw130]⟩

private def pw131 := cornerPower qLo qHi (14189797/16777216:ℚ) (7668385582300,7668385582317) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (12092645/16777216:ℚ) (5951419498440,5951419498464) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (15170331/16777216:ℚ) (8525066383987,8525066384000) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (7898341/16777216:ℚ) (3029881223150,3029881223177) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw126,pw59,![pw131,pw132,pw133,pw134]⟩

private def gap14Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-5/8:ℚ) pw30.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw30 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap15Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw14.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw135 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw136 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.1)

private def shift_0011100 : Fin 3 → ℚ := ![(2631801/8388608:ℚ), (445889/1048576:ℚ), (-2184323/2097152:ℚ)]

private def mixed_0011100 : ℚ := (-5825/16384:ℚ)

private def form_0011100 : CornerBilinear := cornerBilinearOf 0 shift_0011100 mixed_0011100

private theorem check_0011100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011100) (cross:=mixed_0011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011100) (ps:=profiles) box_0011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt25 pt26 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw44,pw135,pw29,pw136] (by decide +kernel) (gx:=gap14Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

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

private def pw137 := cornerPower qLo qHi (17890779/16777216:ℚ) (11072234654329,11072234654340) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (11599323/16777216:ℚ) (5571225194428,5571225194453) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (15663653/16777216:ℚ) (8968618966255,8968618966265) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw126,pw0,![pw137,pw138,pw139,pw138]⟩

private def pw140 := cornerPower qLo qHi (2351473/2097152:ℚ) (11989156371793,11989156371810) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (1302897/2097152:ℚ) (4702803464404,4702803464431) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (1842831/2097152:ℚ) (8147291065953,8147291065967) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw140,pw141,pw142,pw141]⟩

private def gap16Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap17Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw143 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.1)

private def pw144 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.1)

private def shift_001111 : Fin 3 → ℚ := ![(735583/8388608:ℚ), (11193/131072:ℚ), (-6454171/8388608:ℚ)]

private def mixed_001111 : ℚ := (38027/1048576:ℚ)

private def form_001111 : CornerBilinear := cornerBilinearOf 0 shift_001111 mixed_001111

private theorem check_001111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111) (cross:=mixed_001111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111) (ps:=profiles) box_001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt28 pt20 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw143,pw15,pw69,pw144] (by decide +kernel) (gx:=gap16Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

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

private def pw145 := cornerPower qLo qHi (1504527/4194304:ℚ) (1969154198766,1969154198790) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (2689777/4194304:ℚ) (4945287938223,4945287938249) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (5698831/4194304:ℚ) (16255469490865,16255469490921) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw19,pw0,![pw145,pw146,pw145,pw147]⟩

private def pw148 := cornerPower qLo qHi (15509679/33554432:ℚ) (2943096095302,2943096095329) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (18044753/33554432:ℚ) (3741215859641,3741215859669) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw19,pw19,![pw148,pw148,pw149,pw149]⟩

private def gap18Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap18 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw150 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.1)

private def pw151 := cornerPower (2-qHi) (2-qLo) (8/11:ℚ) (8761918193088,8761918193121) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def shift_010 : Fin 3 → ℚ := ![(1267537/16777216:ℚ), (1229991/8388608:ℚ), (-10768679/16777216:ℚ)]

private def mixed_010 : ℚ := (-898523/8388608:ℚ)

private def form_010 : CornerBilinear := cornerBilinearOf 0 shift_010 mixed_010

private theorem check_010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010) (cross:=mixed_010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010) (ps:=profiles) box_010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt5 pt30 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw136,pw29,pw150,pw151] (by decide +kernel) (gx:=gap1Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def pw152 := cornerPower qLo qHi (11862455/33554432:ℚ) (1924287955870,1924287955894) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (20251063/33554432:ℚ) (4491738325328,4491738325355) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (21691977/33554432:ℚ) (5008730394522,5008730394548) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (13303369/33554432:ℚ) (2307707087586,2307707087612) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw13,pw19,![pw152,pw153,pw154,pw155]⟩

private def pw156 := cornerPower qLo qHi (13156781/16777216:ℚ) (6802602780422,6802602780443) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (8962477/16777216:ℚ) (3701925219297,3701925219325) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (12009043/16777216:ℚ) (5886338378531,5886338378555) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (573869/16777216:ℚ) (47488906349,47488906354) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw156,pw157,pw158,pw159]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw68.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw68 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap20Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap20 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01100 : Fin 3 → ℚ := ![(175421/2097152:ℚ), (682911/4194304:ℚ), (-6235987/8388608:ℚ)]

private def mixed_01100 : ℚ := (-10843/131072:ℚ)

private def form_01100 : CornerBilinear := cornerBilinearOf 0 shift_01100 mixed_01100

private theorem check_01100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100) (cross:=mixed_01100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100) (ps:=profiles) box_01100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt20 pt32 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw15,pw135,pw105] (by decide +kernel) (gx:=gap19Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_01101 : RayRectangle := box_0110.half true true

private def pw160 := cornerPower qLo qHi (41402029/33554432:ℚ) (13952829110450,13952829110484) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (16236205/33554432:ℚ) (3164581012236,3164581012264) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (25706835/33554432:ℚ) (6555680921792,6555680921814) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw160,pw161,pw162,pw161]⟩

private def pw163 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.1)

private def shift_01101 : Fin 3 → ℚ := ![(490205/4194304:ℚ), (603003/4194304:ℚ), (-6793439/8388608:ℚ)]

private def mixed_01101 : ℚ := (-23395/524288:ℚ)

private def form_01101 : CornerBilinear := cornerBilinearOf 0 shift_01101 mixed_01101

private theorem check_01101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101) (cross:=mixed_01101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101) (ps:=profiles) box_01101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt29 pt33 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw163,pw109,pw94,pw30] (by decide +kernel) (gx:=gap19Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private theorem check_0110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_split box_0110 true check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half false true

private def pw164 := cornerPower qLo qHi (45332013/33554432:ℚ) (16109551690562,16109551690617) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (11777581/33554432:ℚ) (1902511938213,1902511938237) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (21776851/33554432:ℚ) (5039827404379,5039827404406) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw19,pw0,![pw164,pw165,pw166,pw165]⟩

private def gap21Cap : ℚ := 4*(pw48.cert.values.hi)

private theorem gap21 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_uniform pw48 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap22Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap22 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0111 : Fin 3 → ℚ := ![(1267537/16777216:ℚ), (68385/524288:ℚ), (-6522559/8388608:ℚ)]

private def mixed_0111 : ℚ := (-35345/524288:ℚ)

private def form_0111 : CornerBilinear := cornerBilinearOf 0 shift_0111 mixed_0111

private theorem check_0111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111) (cross:=mixed_0111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111) (ps:=profiles) box_0111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt34 pt31 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw151,pw30,pw150,pw136] (by decide +kernel) (gx:=gap21Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private theorem check_011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 false check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 true check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def pw167 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw168 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pt36 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw167,pw167,pw167,pw168]⟩

private def pw169 := cornerPower qLo qHi (64790967/33554432:ℚ) (28374363479451,28374363479653) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (2317897/33554432:ℚ) (144678549821,144678549828) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw169,pw170,pw170,pw170]⟩

private def gap23Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap23 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw171 := cornerPower (2-qHi) (2-qLo) (16/31:ℚ) (7599480737076,7599480737133) (by decide +kernel)

private def pw172 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (HlawkaLower.criticalCornerPowers.2.2.1.1)

private def pw173 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_1 : Fin 3 → ℚ := ![(258635/33554432:ℚ), (2033257/33554432:ℚ), (-23813797/33554432:ℚ)]

private def mixed_1 : ℚ := (-7396733/33554432:ℚ)

private def form_1 : CornerBilinear := cornerBilinearOf 0 shift_1 mixed_1

private theorem check_1 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1) (cross:=mixed_1)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1) (ps:=profiles) box_1 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt35 pt36 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw171,pw172,pw172,pw173] (by decide +kernel) (gx:=gap22Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private theorem check_root : AdaptiveCornerCheck 0 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 8 → Fin 4 → ℚ := ![![(247/1980:ℚ), (1063/2640:ℚ), (3743/7920:ℚ), (0:ℚ)], ![(247/2000:ℚ), (3189/8000:ℚ), (3743/8000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (17/40:ℚ), (3743/7920:ℚ), (0:ℚ)], ![(811/8000:ℚ), (1683/4000:ℚ), (3743/8000:ℚ), (1/100:ℚ)], ![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(3743/7920:ℚ), (1063/2640:ℚ), (247/1980:ℚ)], ![(972356107/2097152000:ℚ), (1692397807/4194304000:ℚ), (557193979/4194304000:ℚ)], ![(3743/7920:ℚ), (17/40:ℚ), (811/7920:ℚ)], ![(3888204883/8388608000:ℚ), (1785534403/4194304000:ℚ), (929334311/8388608000:ℚ)], ![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)], ![(3980731979/8388608000:ℚ), (3385984359/8388608000:ℚ), (510945831/4194304000:ℚ)], ![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)], ![(3980644919/8388608000:ℚ), (347862877/838860800:ℚ), (929334311/8388608000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 8, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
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


end HlawkaExplicitHighZeroBox1001110Ray0
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaExplicitHighZeroBox1101Ray0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(17/90:ℚ), (13/36:ℚ), (9/20:ℚ), (0:ℚ)],![(9/20:ℚ), (13/36:ℚ), (17/90:ℚ)]⟩,
  ⟨![(187/1000:ℚ), (143/400:ℚ), (891/2000:ℚ), (1/100:ℚ)],![(28891003/65536000:ℚ), (609604679/1677721600:ℚ), (1642536221/8388608000:ℚ)]⟩,
  ⟨![(69/440:ℚ), (173/440:ℚ), (9/20:ℚ), (0:ℚ)],![(9/20:ℚ), (173/440:ℚ), (69/440:ℚ)]⟩,
  ⟨![(621/4000:ℚ), (1557/4000:ℚ), (891/2000:ℚ), (1/100:ℚ)],![(115563997/262144000:ℚ), (1657181087/4194304000:ℚ), (688098961/4194304000:ℚ)]⟩,
  ⟨![(69/440:ℚ), (13/36:ℚ), (1909/3960:ℚ), (0:ℚ)],![(1909/3960:ℚ), (13/36:ℚ), (69/440:ℚ)]⟩,
  ⟨![(621/4000:ℚ), (143/400:ℚ), (1909/4000:ℚ), (1/100:ℚ)],![(3963534373/8388608000:ℚ), (304887571/838860800:ℚ), (1376197917/8388608000:ℚ)]⟩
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

private def box_00 : RayRectangle := box_0.half true false

private def box_000 : RayRectangle := box_00.half false false

private def box_0000 : RayRectangle := box_000.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.1)

private def pw1 := cornerPower qLo qHi (5412309/8388608:ℚ) (4993097414628,4993097414655) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (11364907/8388608:ℚ) (16181489376758,16181489376813) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw1,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (HlawkaLower.criticalCornerPowers.1.1)

private def pw4 := cornerPower qLo qHi (518045/2097152:ℚ) (1090214194374,1090214194394) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (2627683/2097152:ℚ) (14296709120434,14296709120471) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (1566621/2097152:ℚ) (6298529896947,6298529896970) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (15768337/33554432:ℚ) (3021268764713,3021268764741) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (34563311/33554432:ℚ) (10480723215709,10480723215715) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (32545553/33554432:ℚ) (9527658725647,9527658725653) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw8,pw7,pw9]⟩

private def pw10 := cornerPower qLo qHi (1425115/16777216:ℚ) (200775738091,200775738099) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (15352101/16777216:ℚ) (8687531726037,8687531726048) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (9813723/16777216:ℚ) (4274489591473,4274489591501) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw12,pw12]⟩

private def pw13 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (HlawkaLower.criticalCornerPowers.1.2.2.2.1)

private def pw14 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.1)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (HlawkaLower.criticalCornerPowers.2.2.1.1)

private def pw16 := cornerPower (2-qHi) (2-qLo) (8/11:ℚ) (8761918193088,8761918193121) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw17 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw18 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.1)

private def shift_0000 : Fin 3 → ℚ := ![(856629/8388608:ℚ), (3392527/8388608:ℚ), (-2043545/4194304:ℚ)]

private def mixed_0000 : ℚ := (442409/4194304:ℚ)

private def form_0000 : CornerBilinear := cornerBilinearOf 0 shift_0000 mixed_0000

private theorem check_0000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000) (cross:=mixed_0000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000) (ps:=profiles) box_0000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw16,pw17,pw18] (by decide +kernel) (gx:=gap0Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_0001 : RayRectangle := box_000.half true true

private def pw19 := cornerPower qLo qHi (0:ℚ) (0,0) (HlawkaLower.criticalCornerPowers.1.2.2.1)

private def pw20 := cornerPower qLo qHi (1884013/33554432:ℚ) (104169671527,104169671534) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (35438445/33554432:ℚ) (10904427363664,10904427363673) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (31670419/33554432:ℚ) (9124806221900,9124806221908) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw19,![pw20,pw21,pw22,pw20]⟩

private def pw23 := cornerPower qLo qHi (7600969/33554432:ℚ) (950359473006,950359473024) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (24378185/33554432:ℚ) (6026827951834,6026827951858) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (25953463/33554432:ℚ) (6655645444754,6655645444775) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (9176247/33554432:ℚ) (1280948627850,1280948627871) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw19,![pw23,pw24,pw25,pw26]⟩

private def gap1Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw27 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw28 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.1)

private def pw29 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.1)

private def pw30 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0001 : Fin 3 → ℚ := ![(3459291/16777216:ℚ), (667913/2097152:ℚ), (-2341057/8388608:ℚ)]

private def mixed_0001 : ℚ := (-139233/2097152:ℚ)

private def form_0001 : CornerBilinear := cornerBilinearOf 0 shift_0001 mixed_0001

private theorem check_0001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001) (cross:=mixed_0001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001) (ps:=profiles) box_0001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt3 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw28,pw29,pw30] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private theorem check_000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_split box_000 true check_0000 check_0001

private def box_001 : RayRectangle := box_00.half false true

private def pw31 := cornerPower qLo qHi (1294197/4194304:ℚ) (1551042924004,1551042924026) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (2900107/4194304:ℚ) (5572066418014,5572066418039) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (5488501/4194304:ℚ) (15314889286171,15314889286217) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw19,pw0,![pw31,pw32,pw31,pw33]⟩

private def pw34 := cornerPower qLo qHi (889845/2097152:ℚ) (2569767448858,2569767448885) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (1207307/2097152:ℚ) (4167798089380,4167798089408) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw19,pw19,![pw34,pw34,pw35,pw35]⟩

private def gap2Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap2 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw36 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.1)

private def pw37 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.1)

private def pw38 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.1)

private def shift_001 : Fin 3 → ℚ := ![(158731/1048576:ℚ), (1752057/8388608:ℚ), (-976735/2097152:ℚ)]

private def mixed_001 : ℚ := (-610895/4194304:ℚ)

private def form_001 : CornerBilinear := cornerBilinearOf 0 shift_001 mixed_001

private theorem check_001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001) (cross:=mixed_001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001) (ps:=profiles) box_001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt5 pt6 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw14,pw36,pw37,pw38] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private theorem check_00 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_split box_00 false check_000 check_001

private def box_01 : RayRectangle := box_0.half true true

private def box_010 : RayRectangle := box_01.half false false

private def box_0100 : RayRectangle := box_010.half true false

private def box_01000 : RayRectangle := box_0100.half true false

private def box_010000 : RayRectangle := box_01000.half false false

private def box_0100000 : RayRectangle := box_010000.half true false

private def box_01000000 : RayRectangle := box_0100000.half true false

private def pw39 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.1)

private def pw40 := cornerPower qLo qHi (3242599/33554432:ℚ) (246314665646,246314665656) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (34699879/33554432:ℚ) (10546435291850,10546435291857) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (32408985/33554432:ℚ) (9464369639424,9464369639431) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw0,pw39,![pw40,pw41,pw42,pw40]⟩

private def pw43 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw44 := cornerPower qLo qHi (575119/4194304:ℚ) (428876636675,428876636687) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (3720847/4194304:ℚ) (8270909606362,8270909606376) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (3619185/4194304:ℚ) (7915612843412,7915612843428) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (473457/4194304:ℚ) (315093349011,315093349021) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw43,pw19,![pw44,pw45,pw46,pw47]⟩

private def pw48 := cornerPower qLo qHi (6089665/33554432:ℚ) (668797678847,668797678862) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (29158337/33554432:ℚ) (8004563776127,8004563776142) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (29561919/33554432:ℚ) (8180873775416,8180873775430) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (2298943/33554432:ℚ) (142807916101,142807916109) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw43,pw39,![pw48,pw49,pw50,pw51]⟩

private def pw52 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.1)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw17.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw53 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.1)

private def gap4Cap : ℚ := 4*(pw53.cert.values.hi)

private theorem gap4 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_uniform pw53 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw54 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (HlawkaLower.criticalCornerPowers.2.1.1)

private def pw55 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.1)

private def pw56 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_01000000 : Fin 3 → ℚ := ![(4025447/16777216:ℚ), (1477365/4194304:ℚ), (-415259/524288:ℚ)]

private def mixed_01000000 : ℚ := (-130127/262144:ℚ)

private def form_01000000 : CornerBilinear := cornerBilinearOf 0 shift_01000000 mixed_01000000

private theorem check_01000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01000000) (cross:=mixed_01000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01000000) (ps:=profiles) box_01000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt8 pt9 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw54,pw55,pw29,pw56] (by decide +kernel) (gx:=gap3Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_01000001 : RayRectangle := box_0100000.half true true

private def pw57 := cornerPower qLo qHi (4686549/33554432:ℚ) (441591537159,441591537171) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (34046677/33554432:ℚ) (10233510338616,10233510338620) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (33062187/33554432:ℚ) (9768484990019,9768484990024) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw0,pw52,![pw57,pw58,pw59,pw57]⟩

private def pw60 := cornerPower qLo qHi (7606437/33554432:ℚ) (951443294610,951443294628) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (28577957/33554432:ℚ) (7753511833168,7753511833184) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (30142299/33554432:ℚ) (8436896479852,8436896479865) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (782171/33554432:ℚ) (25860138564,25860138568) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw43,pw52,![pw60,pw61,pw62,pw63]⟩

private def pw64 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.1)

private def gap5Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw64.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw64 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw65 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (HlawkaLower.criticalCornerPowers.2.2.1.2.1)

private def shift_01000001 : Fin 3 → ℚ := ![(3881591/16777216:ℚ), (355015/1048576:ℚ), (-343331/524288:ℚ)]

private def mixed_01000001 : ℚ := (-36411/131072:ℚ)

private def form_01000001 : CornerBilinear := cornerBilinearOf 0 shift_01000001 mixed_01000001

private theorem check_01000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01000001) (cross:=mixed_01000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01000001) (ps:=profiles) box_01000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt11 pt10 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw55,pw18,pw65] (by decide +kernel) (gx:=gap3Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private theorem check_0100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100000 :=
  adaptiveCornerCheck_split box_0100000 true check_01000000 check_01000001

private def box_0100001 : RayRectangle := box_010000.half true true

private def box_01000010 : RayRectangle := box_0100001.half false false

private def box_010000100 : RayRectangle := box_01000010.half false false

private theorem check_010000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010000100 :=
  adaptiveCornerCheck_omitted (r:=box_010000100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(527515193131,527515193144),
    (1975308641971,1975308642033),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_010000101 : RayRectangle := box_01000010.half false true

private theorem check_010000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010000101 :=
  adaptiveCornerCheck_omitted (r:=box_010000101) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(234754012125,234754012134),
    (0,0),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01000010 :=
  adaptiveCornerCheck_split box_01000010 false check_010000100 check_010000101

private def box_01000011 : RayRectangle := box_0100001.half false true

private def pw66 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.1)

private def pw67 := cornerPower qLo qHi (6088225/33554432:ℚ) (668547037452,668547037467) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (31254049/33554432:ℚ) (8935400971531,8935400971540) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (31660511/33554432:ℚ) (9120282091769,9120282091777) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (1893921/33554432:ℚ) (105039291296,105039291302) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw66,pw52,![pw67,pw68,pw69,pw70]⟩

private def pw71 := cornerPower qLo qHi (2307001/8388608:ℚ) (1292418801899,1292418801920) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (7549881/8388608:ℚ) (8462297558665,8462297558678) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (8178759/8388608:ℚ) (9606417722080,9606417722086) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (1258425/8388608:ℚ) (494548321453,494548321466) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw66,pw13,![pw71,pw72,pw73,pw74]⟩

private def pw75 := cornerPower qLo qHi (83333/262144:ℚ) (1626027399895,1626027399918) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (214405/262144:ℚ) (7271513728681,7271513728700) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (244347/262144:ℚ) (8945538343265,8945538343275) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (17797/262144:ℚ) (140753015769,140753015776) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw43,pw13,![pw75,pw76,pw77,pw78]⟩

private def gap6Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw17.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap7Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw56.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw56 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw79 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw80 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.1)

private def shift_01000011 : Fin 3 → ℚ := ![(1322071/8388608:ℚ), (124837/524288:ℚ), (-485483/2097152:ℚ)]

private def mixed_01000011 : ℚ := (9949/32768:ℚ)

private def form_01000011 : CornerBilinear := cornerBilinearOf 0 shift_01000011 mixed_01000011

private theorem check_01000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01000011) (cross:=mixed_01000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01000011) (ps:=profiles) box_01000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt14 pt12 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw79,pw80,pw18,pw65] (by decide +kernel) (gx:=gap6Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private theorem check_0100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100001 :=
  adaptiveCornerCheck_split box_0100001 false check_01000010 check_01000011

private theorem check_010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010000 :=
  adaptiveCornerCheck_split box_010000 true check_0100000 check_0100001

private def box_010001 : RayRectangle := box_01000.half false true

private def pw81 := cornerPower qLo qHi (7055011/16777216:ℚ) (2533389230066,2533389230093) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (11249315/16777216:ℚ) (5307137114015,5307137114041) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (13916509/16777216:ℚ) (7435626090175,7435626090192) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (1333597/16777216:ℚ) (180727486802,180727486810) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw81,pw82,pw83,pw84]⟩

private def gap8Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap9Cap : ℚ := 4*(pw52.cert.values.hi)

private theorem gap9 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_uniform pw52 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw85 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.1)

private def pw86 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw87 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def shift_010001 : Fin 3 → ℚ := ![(3176213/16777216:ℚ), (1194287/4194304:ℚ), (-3201511/4194304:ℚ)]

private def mixed_010001 : ℚ := (-443381/1048576:ℚ)

private def form_010001 : CornerBilinear := cornerBilinearOf 0 shift_010001 mixed_010001

private theorem check_010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010001) (cross:=mixed_010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010001) (ps:=profiles) box_010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt15 pt5 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw85,pw86,pw80,pw87] (by decide +kernel) (gx:=gap8Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_01000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01000 :=
  adaptiveCornerCheck_split box_01000 false check_010000 check_010001

private def box_01001 : RayRectangle := box_0100.half true true

private def box_010010 : RayRectangle := box_01001.half false false

private def box_0100100 : RayRectangle := box_010010.half false false

private theorem check_0100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100100 :=
  adaptiveCornerCheck_omitted (r:=box_0100100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(1582545579396,1582545579418),
    (2962962962958,2962962963027),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0100101 : RayRectangle := box_010010.half false true

private def box_01001010 : RayRectangle := box_0100101.half true false

private def box_010010100 : RayRectangle := box_01001010.half false false

private theorem check_010010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010010100 :=
  adaptiveCornerCheck_omitted (r:=box_010010100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(1582545579396,1582545579418),
    (4444444444440,4444444444509),
    (5634096291049,5634096291111)⟩,⟨(527515193131,527515193144),
    (1975308641971,1975308642033),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_010010101 : RayRectangle := box_01001010.half false true

private def pw88 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw89 := cornerPower qLo qHi (9993977/33554432:ℚ) (1466531597763,1466531597785) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (28868345/33554432:ℚ) (7878754391208,7878754391224) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (31949063/33554432:ℚ) (9252377621293,9252377621301) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (3702521/33554432:ℚ) (303942130830,303942130840) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw88,pw13,![pw89,pw90,pw91,pw92]⟩

private def pw93 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.1)

private def pw94 := cornerPower qLo qHi (13276423/33554432:ℚ) (2300302942680,2300302942706) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (27956487/33554432:ℚ) (7487973709583,7487973709600) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (32860921/33554432:ℚ) (9674402143800,9674402143805) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (6984967/33554432:ℚ) (831213310781,831213310798) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw88,pw93,![pw94,pw95,pw96,pw97]⟩

private def pw98 := cornerPower qLo qHi (14084027/33554432:ℚ) (2525995750037,2525995750063) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (26666939/33554432:ℚ) (6947965188513,6947965188533) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (32053317/33554432:ℚ) (9300276026158,9300276026165) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (5695419/33554432:ℚ) (601483207534,601483207548) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw43,pw93,![pw98,pw99,pw100,pw101]⟩

private def gap10Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-3/4:ℚ) pw17.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap11Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw27.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw102 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw103 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_010010101 : Fin 3 → ℚ := ![(4056301/8388608:ℚ), (645843/1048576:ℚ), (-2939735/2097152:ℚ)]

private def mixed_010010101 : ℚ := (-134957/131072:ℚ)

private def form_010010101 : CornerBilinear := cornerBilinearOf 0 shift_010010101 mixed_010010101

private theorem check_010010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010010101) (cross:=mixed_010010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010010101) (ps:=profiles) box_010010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt18 pt15 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw85,pw102,pw18,pw103] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private theorem check_01001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01001010 :=
  adaptiveCornerCheck_split box_01001010 false check_010010100 check_010010101

private def box_01001011 : RayRectangle := box_0100101.half true true

private theorem check_01001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01001011 :=
  adaptiveCornerCheck_omitted (r:=box_01001011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(1111111111109,1111111111128),
    (2962962962958,2962962963027),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100101 :=
  adaptiveCornerCheck_split box_0100101 true check_01001010 check_01001011

private theorem check_010010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010010 :=
  adaptiveCornerCheck_split box_010010 false check_0100100 check_0100101

private def box_010011 : RayRectangle := box_01001.half false true

private def pw104 := cornerPower qLo qHi (2183017/4194304:ℚ) (3552222965599,3552222965626) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (3231593/4194304:ℚ) (6614754064463,6614754064485) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (4108439/4194304:ℚ) (9677477816967,9677477816972) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (1134441/4194304:ℚ) (1258736077358,1258736077378) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw43,pw3,![pw104,pw105,pw106,pw107]⟩

private def pw108 := cornerPower qLo qHi (2593245/4194304:ℚ) (4666958157567,4666958157594) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (3698211/4194304:ℚ) (8191301728767,8191301728781) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (496093/4194304:ℚ) (339301928986,339301928997) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw108,pw108,pw109,pw110]⟩

private def gap12Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw27.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw111 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.1)

private def pw112 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_010011 : Fin 3 → ℚ := ![(523297/4194304:ℚ), (147333/1048576:ℚ), (-1059243/2097152:ℚ)]

private def mixed_010011 : ℚ := (80787/524288:ℚ)

private def form_010011 : CornerBilinear := cornerBilinearOf 0 shift_010011 mixed_010011

private theorem check_010011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010011) (cross:=mixed_010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010011) (ps:=profiles) box_010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt20 pt16 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw111,pw112,pw18,pw87] (by decide +kernel) (gx:=gap8Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private theorem check_01001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01001 :=
  adaptiveCornerCheck_split box_01001 false check_010010 check_010011

private theorem check_0100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100 :=
  adaptiveCornerCheck_split box_0100 true check_01000 check_01001

private def box_0101 : RayRectangle := box_010.half true true

private def box_01010 : RayRectangle := box_0101.half false false

private def box_010100 : RayRectangle := box_01010.half true false

private def box_0101000 : RayRectangle := box_010100.half false false

private def box_01010000 : RayRectangle := box_0101000.half true false

private theorem check_01010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010000 :=
  adaptiveCornerCheck_omitted (r:=box_01010000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(4017478628693,4017478628721),
    (6666666666663,6666666666715),
    (7596218781107,7596218781148)⟩,⟨(3333333333331,3333333333358),
    (5634096291049,5634096291111),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_01010001 : RayRectangle := box_0101000.half true true

private theorem check_01010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010001 :=
  adaptiveCornerCheck_omitted (r:=box_01010001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(5521833861285,5521833861310),
    (7596218781107,7596218781148),
    (8451144436577,8451144436606)⟩,⟨(4747636738191,4747636738218),
    (6666666666663,6666666666715),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0101000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101000 :=
  adaptiveCornerCheck_split box_0101000 true check_01010000 check_01010001

private def box_0101001 : RayRectangle := box_010100.half false true

private theorem check_0101001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101001 :=
  adaptiveCornerCheck_omitted (r:=box_0101001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(4747636738191,4747636738218),
    (6666666666663,6666666666715),
    (8451144436577,8451144436606)⟩,⟨(2697513854924,2697513854951),
    (4444444444440,4444444444509),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010100 :=
  adaptiveCornerCheck_split box_010100 false check_0101000 check_0101001

private def box_010101 : RayRectangle := box_01010.half true true

private def box_0101010 : RayRectangle := box_010101.half false false

private def box_01010100 : RayRectangle := box_0101010.half true false

private theorem check_01010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010100 :=
  adaptiveCornerCheck_omitted (r:=box_01010100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(7195706193738,7195706193757),
    (8451144436577,8451144436606),
    (9248618931175,9248618931191)⟩,⟨(6338358327432,6338358327455),
    (7596218781107,7596218781148),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_01010101 : RayRectangle := box_0101010.half true true

private def box_010101010 : RayRectangle := box_01010101.half false false

private def pw113 := cornerPower qLo qHi (27992365/33554432:ℚ) (7503210443603,7503210443621) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (32186669/33554432:ℚ) (9361676145641,9361676145648) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (34922195/33554432:ℚ) (10653730364295,10653730364303) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw0,pw66,![pw113,pw114,pw115,pw113]⟩

private def pw116 := cornerPower qLo qHi (31499217/33554432:ℚ) (9046749563573,9046749563582) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (35609647/33554432:ℚ) (10988039406443,10988039406453) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw116,pw116,pw117,pw116]⟩

private def pw118 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw119 := cornerPower qLo qHi (7189519/8388608:ℚ) (7831108837061,7831108837077) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (7713807/8388608:ℚ) (8755357259911,8755357259922) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (8539121/8388608:ℚ) (10285871373053,10285871373058) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (6665231/8388608:ℚ) (6945481423894,6945481423914) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw118,pw66,![pw119,pw120,pw121,pw122]⟩

private def pw123 := cornerPower qLo qHi (16139181/16777216:ℚ) (9403981401076,9403981401083) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (15090605/16777216:ℚ) (8454165259408,8454165259421) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (17415251/16777216:ℚ) (10609428543508,10609428543515) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw118,pw0,![pw123,pw124,pw125,pw124]⟩

private def gap13Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-15/16:ℚ) pw80.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw80 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap14Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw102.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw102 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_010101010 : Fin 3 → ℚ := ![(2586047/16777216:ℚ), (376903/1048576:ℚ), (-406161/524288:ℚ)]

private def mixed_010101010 : ℚ := (-6717/65536:ℚ)

private def form_010101010 : CornerBilinear := cornerBilinearOf 0 shift_010101010 mixed_010101010

private theorem check_010101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010101010) (cross:=mixed_010101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010101010) (ps:=profiles) box_010101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt23 pt24 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw29,pw55,pw29] (by decide +kernel) (gx:=gap13Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_010101011 : RayRectangle := box_01010101.half false true

private theorem check_010101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010101011 :=
  adaptiveCornerCheck_omitted (r:=box_010101011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(9027666856548,9027666856557),
    (9248618931175,9248618931191),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010101 :=
  adaptiveCornerCheck_split box_01010101 false check_010101010 check_010101011

private theorem check_0101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101010 :=
  adaptiveCornerCheck_split box_0101010 true check_01010100 check_01010101

private def box_0101011 : RayRectangle := box_010101.half false true

private theorem check_0101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101011 :=
  adaptiveCornerCheck_omitted (r:=box_0101011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (6666666666663,6666666666715),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010101 :=
  adaptiveCornerCheck_split box_010101 false check_0101010 check_0101011

private theorem check_01010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010 :=
  adaptiveCornerCheck_split box_01010 true check_010100 check_010101

private def box_01011 : RayRectangle := box_0101.half false true

private def box_010110 : RayRectangle := box_01011.half true false

private def box_0101100 : RayRectangle := box_010110.half false false

private theorem check_0101100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101100 :=
  adaptiveCornerCheck_omitted (r:=box_0101100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(4747636738191,4747636738218),
    (6666666666663,6666666666715),
    (8451144436577,8451144436606)⟩,⟨(1582545579396,1582545579418),
    (2962962962958,2962962963027),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0101101 : RayRectangle := box_010110.half false true

private def pw126 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw127 := cornerPower qLo qHi (19157727/33554432:ℚ) (4113492956500,4113492956527) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (23352031/33554432:ℚ) (5629721472403,5629721472428) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (31173921/33554432:ℚ) (8899119477969,8899119477979) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (6574815/33554432:ℚ) (755193725365,755193725382) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw126,pw3,![pw127,pw128,pw129,pw130]⟩

private def pw131 := cornerPower qLo qHi (3250497/4194304:ℚ) (6676188456040,6676188456062) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (2726209/4194304:ℚ) (5051871737134,5051871737160) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (4089535/4194304:ℚ) (9606996695021,9606996695027) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (1677633/4194304:ℚ) (2340149788699,2340149788725) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw126,pw43,![pw131,pw132,pw133,pw134]⟩

private def pw135 := cornerPower qLo qHi (27677497/33554432:ℚ) (7369882353682,7369882353700) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (19288889/33554432:ℚ) (4158219132018,4158219132046) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (31042759/33554432:ℚ) (8839847755552,8839847755563) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (10900281/33554432:ℚ) (1682842524587,1682842524610) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw3,pw43,![pw135,pw136,pw137,pw138]⟩

private def gap15Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap16Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw14.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw139 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.1)

private def pw140 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def shift_0101101 : Fin 3 → ℚ := ![(2111851/8388608:ℚ), (679495/2097152:ℚ), (-3078385/4194304:ℚ)]

private def mixed_0101101 : ℚ := (-10661/65536:ℚ)

private def form_0101101 : CornerBilinear := cornerBilinearOf 0 shift_0101101 mixed_0101101

private theorem check_0101101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101101) (cross:=mixed_0101101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101101) (ps:=profiles) box_0101101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt27 pt21 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw112,pw139,pw18,pw140] (by decide +kernel) (gx:=gap15Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010110 :=
  adaptiveCornerCheck_split box_010110 false check_0101100 check_0101101

private def box_010111 : RayRectangle := box_01011.half true true

private theorem check_010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010111 :=
  adaptiveCornerCheck_omitted (r:=box_010111) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4747636738191,4747636738218),
    (8451144436577,8451144436606),
    (6666666666663,6666666666715)⟩,⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(3333333333331,3333333333358),
    (4444444444440,4444444444509),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01011 :=
  adaptiveCornerCheck_split box_01011 true check_010110 check_010111

private theorem check_0101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101 :=
  adaptiveCornerCheck_split box_0101 false check_01010 check_01011

private theorem check_010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_split box_010 true check_0100 check_0101

private def box_011 : RayRectangle := box_01.half false true

private def box_0110 : RayRectangle := box_011.half true false

private def box_01100 : RayRectangle := box_0110.half false false

private def pw141 := cornerPower qLo qHi (5407755/16777216:ℚ) (1662146733280,1662146733304) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (9602059/16777216:ℚ) (4129291857645,4129291857673) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (11369461/16777216:ℚ) (5397255846730,5397255846756) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (7175157/16777216:ℚ) (2602109571524,2602109571551) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw13,pw19,![pw141,pw142,pw143,pw144]⟩

private def pw145 := cornerPower qLo qHi (24268005/33554432:ℚ) (5983712360175,5983712360199) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (15879397/33554432:ℚ) (3055065363205,3055065363233) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (26063643/33554432:ℚ) (6700484372933,6700484372954) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (897819/33554432:ℚ) (32177302017,32177302021) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw145,pw146,pw147,pw148]⟩

private def gap17Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw27.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap18Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap18 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01100 : Fin 3 → ℚ := ![(2747165/16777216:ℚ), (979763/4194304:ℚ), (-5371391/8388608:ℚ)]

private def mixed_01100 : ℚ := (-19219/131072:ℚ)

private def form_01100 : CornerBilinear := cornerBilinearOf 0 shift_01100 mixed_01100

private theorem check_01100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100) (cross:=mixed_01100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100) (ps:=profiles) box_01100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt21 pt29 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw17,pw86,pw85] (by decide +kernel) (gx:=gap17Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_01101 : RayRectangle := box_0110.half false true

private def pw149 := cornerPower qLo qHi (27911661/33554432:ℚ) (7468952990666,7468952990683) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (11134445/33554432:ℚ) (1740500199421,1740500199445) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (22419987/33554432:ℚ) (5277764753338,5277764753364) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (5642771/33554432:ℚ) (592694572996,592694573010) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw19,pw3,![pw149,pw150,pw151,pw152]⟩

private def gap19Cap : ℚ := 4*(pw52.cert.values.hi)

private theorem gap19 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_uniform pw52 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01101 : Fin 3 → ℚ := ![(158731/1048576:ℚ), (386147/2097152:ℚ), (-5285533/8388608:ℚ)]

private def mixed_01101 : ℚ := (-110823/1048576:ℚ)

private def form_01101 : CornerBilinear := cornerBilinearOf 0 shift_01101 mixed_01101

private theorem check_01101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101) (cross:=mixed_01101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101) (ps:=profiles) box_01101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt30 pt7 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw112,pw30,pw37,pw30] (by decide +kernel) (gx:=gap19Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private theorem check_0110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_split box_0110 false check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half true true

private def box_01110 : RayRectangle := box_0111.half false false

private def pw153 := cornerPower qLo qHi (8650349/8388608:ℚ) (10499033234324,10499033234330) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (4456045/8388608:ℚ) (3668992938281,3668992938309) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (8126867/8388608:ℚ) (9509993515988,9509993515995) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw153,pw154,pw155,pw154]⟩

private def pw156 := cornerPower qLo qHi (38246677/33554432:ℚ) (12305388161443,12305388161464) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (13080853/33554432:ℚ) (2246828513045,2246828513071) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (28862187/33554432:ℚ) (7876090801954,7876090801969) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw156,pw157,pw158,pw157]⟩

private def gap20Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw159 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw160 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_01110 : Fin 3 → ℚ := ![(1544537/8388608:ℚ), (795495/4194304:ℚ), (-1428325/2097152:ℚ)]

private def mixed_01110 : ℚ := (-30809/524288:ℚ)

private def form_01110 : CornerBilinear := cornerBilinearOf 0 shift_01110 mixed_01110

private theorem check_01110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01110) (cross:=mixed_01110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01110) (ps:=profiles) box_01110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt32 pt30 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw159,pw111,pw18,pw160] (by decide +kernel) (gx:=gap17Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_01111 : RayRectangle := box_0111.half false true

private def pw161 := cornerPower qLo qHi (42142319/33554432:ℚ) (14350314609662,14350314609700) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (8587887/33554432:ℚ) (1153236649218,1153236649237) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (24966545/33554432:ℚ) (6258991679843,6258991679865) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw19,pw0,![pw161,pw162,pw163,pw162]⟩

private def shift_01111 : Fin 3 → ℚ := ![(3096213/16777216:ℚ), (401317/2097152:ℚ), (-2921025/4194304:ℚ)]

private def mixed_01111 : ℚ := (-125993/1048576:ℚ)

private def form_01111 : CornerBilinear := cornerBilinearOf 0 shift_01111 mixed_01111

private theorem check_01111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01111) (cross:=mixed_01111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01111) (ps:=profiles) box_01111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt33 pt31 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw28,pw14,pw102,pw140] (by decide +kernel) (gx:=gap19Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_0111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_split box_0111 false check_01110 check_01111

private theorem check_011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 true check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 false check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 true check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def pw164 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw165 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pt35 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw164,pw164,pw164,pw165]⟩

private def pw166 := cornerPower qLo qHi (61976451/33554432:ℚ) (26445741826698,26445741826874) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (5132413/33554432:ℚ) (510007696408,510007696421) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw166,pw167,pw167,pw167]⟩

private def gap21Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap21 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap22Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap22 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw168 := cornerPower (2-qHi) (2-qLo) (8/15:ℚ) (7703609050871,7703609050926) (by decide +kernel)

private def pw169 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_1 : Fin 3 → ℚ := ![(1765689/33554432:ℚ), (3340719/33554432:ℚ), (-18941463/33554432:ℚ)]

private def mixed_1 : ℚ := (-9454551/33554432:ℚ)

private def form_1 : CornerBilinear := cornerBilinearOf 0 shift_1 mixed_1

private theorem check_1 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1) (cross:=mixed_1)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1) (ps:=profiles) box_1 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt34 pt35 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw168,pw139,pw17,pw169] (by decide +kernel) (gx:=gap21Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private theorem check_root : AdaptiveCornerCheck 0 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 6 → Fin 4 → ℚ := ![![(17/90:ℚ), (13/36:ℚ), (9/20:ℚ), (0:ℚ)], ![(187/1000:ℚ), (143/400:ℚ), (891/2000:ℚ), (1/100:ℚ)], ![(69/440:ℚ), (173/440:ℚ), (9/20:ℚ), (0:ℚ)], ![(621/4000:ℚ), (1557/4000:ℚ), (891/2000:ℚ), (1/100:ℚ)], ![(69/440:ℚ), (13/36:ℚ), (1909/3960:ℚ), (0:ℚ)], ![(621/4000:ℚ), (143/400:ℚ), (1909/4000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(9/20:ℚ), (13/36:ℚ), (17/90:ℚ)], ![(28891003/65536000:ℚ), (609604679/1677721600:ℚ), (1642536221/8388608000:ℚ)], ![(9/20:ℚ), (173/440:ℚ), (69/440:ℚ)], ![(115563997/262144000:ℚ), (1657181087/4194304000:ℚ), (688098961/4194304000:ℚ)], ![(1909/3960:ℚ), (13/36:ℚ), (69/440:ℚ)], ![(3963534373/8388608000:ℚ), (304887571/838860800:ℚ), (1376197917/8388608000:ℚ)]]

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


end HlawkaExplicitHighZeroBox1101Ray0
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaExplicitHighZeroBox1001111Ray0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)]⟩,
  ⟨![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(3975432039/8388608000:ℚ), (106009687/262144000:ℚ), (1020865977/8388608000:ℚ)]⟩,
  ⟨![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)]⟩,
  ⟨![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(3974543759/8388608000:ℚ), (348585287/838860800:ℚ), (928211371/8388608000:ℚ)]⟩,
  ⟨![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)]⟩,
  ⟨![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)],![(406717747/838860800:ℚ), (3393192299/8388608000:ℚ), (928238231/8388608000:ℚ)]⟩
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

private def pw1 := cornerPower qLo qHi (2981661/4194304:ℚ) (5822452555674,5822452555698) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (5406947/4194304:ℚ) (14955778129069,14955778129112) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw1,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (HlawkaLower.criticalCornerPowers.1.1)

private def pw4 := cornerPower qLo qHi (4642705/16777216:ℚ) (1305184970235,1305184970256) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (20523119/16777216:ℚ) (13763263156739,13763263156772) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (13031313/16777216:ℚ) (6700069985984,6700069986006) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (4348813/8388608:ℚ) (3530041569308,3530041569336) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (8234099/8388608:ℚ) (9709643943136,9709643943141) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (8543117/8388608:ℚ) (10293501501110,10293501501115) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw8,pw7,pw9]⟩

private def pw10 := cornerPower qLo qHi (1593733/16777216:ℚ) (239709900469,239709900478) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (15183483/16777216:ℚ) (8536783577449,8536783577462) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (9982341/16777216:ℚ) (4391478661404,4391478661431) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw12,pw12]⟩

private def pw13 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (HlawkaLower.criticalCornerPowers.1.2.2.2.1)

private def pw14 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.1)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.1)

private def pw16 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.1)

private def pw17 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.1)

private def pw18 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.1)

private def shift_0000 : Fin 3 → ℚ := ![(4761/4194304:ℚ), (662689/2097152:ℚ), (-2729543/4194304:ℚ)]

private def mixed_0000 : ℚ := (90023/1048576:ℚ)

private def form_0000 : CornerBilinear := cornerBilinearOf 0 shift_0000 mixed_0000

private theorem check_0000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000) (cross:=mixed_0000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000) (ps:=profiles) box_0000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw16,pw17,pw18] (by decide +kernel) (gx:=gap0Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_0001 : RayRectangle := box_000.half true true

private def pw19 := cornerPower qLo qHi (0:ℚ) (0,0) (HlawkaLower.criticalCornerPowers.1.2.2.1)

private def pw20 := cornerPower qLo qHi (2901133/33554432:ℚ) (206488561316,206488561325) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (36455565/33554432:ℚ) (11404618112249,11404618112262) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (30653299/33554432:ℚ) (8664715160417,8664715160429) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw19,![pw20,pw21,pw22,pw20]⟩

private def pw23 := cornerPower qLo qHi (9247217/33554432:ℚ) (1296686306293,1296686306314) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (26024433/33554432:ℚ) (6684514710373,6684514710394) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (24307215/33554432:ℚ) (5999042905533,5999042905557) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (7529999/33554432:ℚ) (936333804499,936333804517) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw19,![pw23,pw24,pw25,pw26]⟩

private def gap1Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw27 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw28 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw29 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.1)

private def pw30 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.1)

private def shift_0001 : Fin 3 → ℚ := ![(1183915/16777216:ℚ), (510631/2097152:ℚ), (-4294215/8388608:ℚ)]

private def mixed_0001 : ℚ := (-62035/1048576:ℚ)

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

private def box_00100 : RayRectangle := box_0010.half true false

private def box_001000 : RayRectangle := box_00100.half false false

private def box_0010000 : RayRectangle := box_001000.half true false

private def pw31 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.1)

private def pw32 := cornerPower qLo qHi (1555043/8388608:ℚ) (691656820205,691656820220) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (8895075/8388608:ℚ) (10973690112398,10973690112408) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (7882141/8388608:ℚ) (9060112251501,9060112251510) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw0,pw31,![pw32,pw33,pw34,pw32]⟩

private def pw35 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw36 := cornerPower qLo qHi (93397/524288:ℚ) (649362888709,649362888724) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (486613/524288:ℚ) (8885238110418,8885238110428) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (430891/524288:ℚ) (7327523859105,7327523859123) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (37675/524288:ℚ) (154017113661,154017113668) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw35,pw19,![pw36,pw37,pw38,pw39]⟩

private def pw40 := cornerPower qLo qHi (9302157/33554432:ℚ) (1308917952872,1308917952893) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (30273677/33554432:ℚ) (8495254552529,8495254552541) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (28446579/33554432:ℚ) (7697092986959,7697092986976) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (913549/33554432:ℚ) (33075398520,33075398524) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw35,pw31,![pw40,pw41,pw42,pw43]⟩

private def pw44 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap2Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw44.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw45 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.1)

private def gap3Cap : ℚ := 4*(pw45.cert.values.hi)

private theorem gap3 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_uniform pw45 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw46 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw47 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.1)

private def pw48 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (HlawkaLower.criticalCornerPowers.2.1.1)

private def shift_0010000 : Fin 3 → ℚ := ![(1570983/16777216:ℚ), (1118029/4194304:ℚ), (-1244727/2097152:ℚ)]

private def mixed_0010000 : ℚ := (-2855/262144:ℚ)

private def form_0010000 : CornerBilinear := cornerBilinearOf 0 shift_0010000 mixed_0010000

private theorem check_0010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010000) (cross:=mixed_0010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010000) (ps:=profiles) box_0010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt6 pt7 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw46,pw47,pw48] (by decide +kernel) (gx:=gap2Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_0010001 : RayRectangle := box_001000.half true true

private def pw49 := cornerPower qLo qHi (9692825/33554432:ℚ) (1397109624496,1397109624517) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (34858649/33554432:ℚ) (10623020625582,10623020625589) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (32250215/33554432:ℚ) (9390987469196,9390987469202) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw49,pw50,pw51,pw49]⟩

private def pw52 := cornerPower qLo qHi (12787117/33554432:ℚ) (2167388505685,2167388505711) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (29564333/33554432:ℚ) (8181932623606,8181932623620) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (29155923/33554432:ℚ) (8003513458488,8003513458503) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (4398509/33554432:ℚ) (399354613990,399354614001) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw35,pw13,![pw52,pw53,pw54,pw55]⟩

private def pw56 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap4Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw56.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw56 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw57 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw58 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.1)

private def pw59 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (HlawkaLower.criticalCornerPowers.2.1.2.2.1)

private def shift_0010001 : Fin 3 → ℚ := ![(1750985/16777216:ℚ), (562313/2097152:ℚ), (-1424729/2097152:ℚ)]

private def mixed_0010001 : ℚ := (-12307/524288:ℚ)

private def form_0010001 : CornerBilinear := cornerBilinearOf 0 shift_0010001 mixed_0010001

private theorem check_0010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010001) (cross:=mixed_0010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010001) (ps:=profiles) box_0010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt9 pt8 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw57,pw58,pw47,pw59] (by decide +kernel) (gx:=gap2Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private theorem check_001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000 :=
  adaptiveCornerCheck_split box_001000 true check_0010000 check_0010001

private def box_001001 : RayRectangle := box_00100.half false true

private def pw60 := cornerPower qLo qHi (8179485/16777216:ℚ) (3202589766515,3202589766542) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (12373789/16777216:ℚ) (6172210259851,6172210259874) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (12792035/16777216:ℚ) (6506129590996,6506129591018) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (209123/16777216:ℚ) (9587982424,9587982427) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw60,pw61,pw62,pw63]⟩

private def gap5Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap6Cap : ℚ := 4*(pw31.cert.values.hi)

private theorem gap6 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_uniform pw31 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw64 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw65 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_001001 : Fin 3 → ℚ := ![(990381/16777216:ℚ), (924495/4194304:ℚ), (-3521537/4194304:ℚ)]

private def mixed_001001 : ℚ := (-75511/262144:ℚ)

private def form_001001 : CornerBilinear := cornerBilinearOf 0 shift_001001 mixed_001001

private theorem check_001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001001) (cross:=mixed_001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001001) (ps:=profiles) box_001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt10 pt5 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw14,pw29,pw64,pw65] (by decide +kernel) (gx:=gap5Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_00100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100 :=
  adaptiveCornerCheck_split box_00100 false check_001000 check_001001

private def box_00101 : RayRectangle := box_0010.half true true

private def box_001010 : RayRectangle := box_00101.half false false

private def box_0010100 : RayRectangle := box_001010.half false false

private def box_00101000 : RayRectangle := box_0010100.half true false

private def pw66 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.1)

private def pw67 := cornerPower qLo qHi (3313109/8388608:ℚ) (2293719254318,2293719254343) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (8555989/8388608:ℚ) (10318094025198,10318094025203) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (8221227/8388608:ℚ) (9685597348354,9685597348360) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw0,pw66,![pw67,pw68,pw69,pw67]⟩

private def pw70 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.1)

private def pw71 := cornerPower qLo qHi (11092889/33554432:ℚ) (1730215688295,1730215688319) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (32064409/33554432:ℚ) (9305377499997,9305377500005) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (30850151/33554432:ℚ) (8753074026214,8753074026224) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (6898585/33554432:ℚ) (814979744205,814979744221) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw70,pw13,![pw71,pw72,pw73,pw74]⟩

private def pw75 := cornerPower qLo qHi (14632703/33554432:ℚ) (2683733341123,2683733341150) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (31409919/33554432:ℚ) (9006133938480,9006133938489) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (31504641/33554432:ℚ) (9049218747002,9049218747011) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (10438399/33554432:ℚ) (1571231435292,1571231435315) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw70,pw66,![pw75,pw76,pw77,pw78]⟩

private def gap7Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-7/8:ℚ) pw64.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw64 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap8Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw65.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw65 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw79 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.1)

private def pw80 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.1)

private def shift_00101000 : Fin 3 → ℚ := ![(2686349/16777216:ℚ), (328747/1048576:ℚ), (-1304083/2097152:ℚ)]

private def mixed_00101000 : ℚ := (19797/262144:ℚ)

private def form_00101000 : CornerBilinear := cornerBilinearOf 0 shift_00101000 mixed_00101000

private theorem check_00101000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00101000) (cross:=mixed_00101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00101000) (ps:=profiles) box_00101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt12 pt13 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw79,pw58,pw80,pw57] (by decide +kernel) (gx:=gap7Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private def box_00101001 : RayRectangle := box_0010100.half true true

private theorem check_00101001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101001 :=
  adaptiveCornerCheck_omitted (r:=box_00101001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010100 :=
  adaptiveCornerCheck_split box_0010100 true check_00101000 check_00101001

private def box_0010101 : RayRectangle := box_001010.half false true

private def pw81 := cornerPower qLo qHi (18559443/33554432:ℚ) (3911753619367,3911753619395) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (31142355/33554432:ℚ) (8884841539925,8884841539935) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (31772205/33554432:ℚ) (9171331046935,9171331046944) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (14365139/33554432:ℚ) (2606371528448,2606371528475) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw70,pw3,![pw81,pw82,pw83,pw84]⟩

private def pw85 := cornerPower qLo qHi (19982637/33554432:ℚ) (4397739997091,4397739997119) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (28371245/33554432:ℚ) (7664810271141,7664810271158) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (30349011/33554432:ℚ) (8528784826919,8528784826931) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (11594029/33554432:ℚ) (1855731861466,1855731861490) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw35,pw3,![pw85,pw86,pw87,pw88]⟩

private def gap9Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw44.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap10Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw65.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw65 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010101 : Fin 3 → ℚ := ![(-605953/16777216:ℚ), (65945/1048576:ℚ), (-343753/1048576:ℚ)]

private def mixed_0010101 : ℚ := (135517/262144:ℚ)

private def form_0010101 : CornerBilinear := cornerBilinearOf 0 shift_0010101 mixed_0010101

private theorem check_0010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010101) (cross:=mixed_0010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010101) (ps:=profiles) box_0010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt15 pt10 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw30,pw47,pw47,pw79] (by decide +kernel) (gx:=gap9Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001010 :=
  adaptiveCornerCheck_split box_001010 false check_0010100 check_0010101

private def box_001011 : RayRectangle := box_00101.half false true

private def pw89 := cornerPower qLo qHi (11784569/16777216:ℚ) (5712904151846,5712904151870) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (13381255/16777216:ℚ) (6987473126111,6987473126131) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (3395961/16777216:ℚ) (795098346742,795098346759) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw89,pw89,pw90,pw91]⟩

private def pw92 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw93 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_001011 : Fin 3 → ℚ := ![(128501/4194304:ℚ), (637099/4194304:ℚ), (-380645/524288:ℚ)]

private def mixed_001011 : ℚ := (-1831/131072:ℚ)

private def form_001011 : CornerBilinear := cornerBilinearOf 0 shift_001011 mixed_001011

private theorem check_001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001011) (cross:=mixed_001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001011) (ps:=profiles) box_001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt16 pt11 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw92,pw92,pw93] (by decide +kernel) (gx:=gap5Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_00101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101 :=
  adaptiveCornerCheck_split box_00101 false check_001010 check_001011

private theorem check_0010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_split box_0010 true check_00100 check_00101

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

private def box_001100100 : RayRectangle := box_00110010.half true false

private theorem check_001100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100100 :=
  adaptiveCornerCheck_omitted (r:=box_001100100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(7195706193738,7195706193757),
    (8451144436577,8451144436606),
    (9248618931175,9248618931191)⟩,⟨(6762016379352,6762016379372),
    (8031758343689,8031758343724),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001100101 : RayRectangle := box_00110010.half true true

private def box_0011001010 : RayRectangle := box_001100101.half false false

private def box_00110010100 : RayRectangle := box_0011001010.half true false

private theorem check_00110010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110010100 :=
  adaptiveCornerCheck_omitted (r:=box_00110010100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(8555388077909,8555388077921),
    (9248618931175,9248618931191),
    (9629511313651,9629511313660)⟩,⟨(8322777298077,8322777298090),
    (9053944576526,9053944576545),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00110010101 : RayRectangle := box_0011001010.half true true

private def box_001100101010 : RayRectangle := box_00110010101.half false false

private def pw94 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw95 := cornerPower qLo qHi (31096509/33554432:ℚ) (8864119543102,8864119543112) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (33193661/33554432:ℚ) (9830124481628,9830124481632) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (33915203/33554432:ℚ) (10170947316343,10170947316347) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw0,pw94,![pw95,pw96,pw97,pw95]⟩

private def pw98 := cornerPower qLo qHi (32975059/33554432:ℚ) (9727715302750,9727715302755) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (34133805/33554432:ℚ) (10275048901153,10275048901158) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw98,pw98,pw99,pw98]⟩

private def pw100 := cornerPower qLo qHi (63/64:ℚ) (9753483836499,9753483836504) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (15654047/16777216:ℚ) (8959902987139,8959902987149) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (16440479/16777216:ℚ) (9683753477038,9683753477043) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (16851809/16777216:ℚ) (10070560428893,10070560428897) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (15391903/16777216:ℚ) (8723257492081,8723257492092) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw100,pw94,![pw101,pw102,pw103,pw104]⟩

private def pw105 := cornerPower qLo qHi (8296951/8388608:ℚ) (9827375475776,9827375475780) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (8165879/8388608:ℚ) (9582450992051,9582450992057) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (8480265/8388608:ℚ) (10173731405472,10173731405477) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw100,pw0,![pw105,pw106,pw107,pw106]⟩

private def pw108 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.1)

private def pw109 := cornerPower (2-qHi) (2-qLo) (64/63:ℚ) (10065575659940,10065575659944) (by decide +kernel)

private def gap11Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-63/64:ℚ) pw109.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-63/64:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw109 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw110 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.1)

private def gap12Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (1:ℚ) pw29.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw29 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001100101010 : Fin 3 → ℚ := ![(1431117/16777216:ℚ), (67959/262144:ℚ), (-452107/524288:ℚ)]

private def mixed_001100101010 : ℚ := (-145/2048:ℚ)

private def form_001100101010 : CornerBilinear := cornerBilinearOf 0 shift_001100101010 mixed_001100101010

private theorem check_001100101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001100101010) (cross:=mixed_001100101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001100101010) (ps:=profiles) box_001100101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt19 pt20 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw80,pw18,pw80] (by decide +kernel) (gx:=gap11Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_001100101011 : RayRectangle := box_00110010101.half false true

private theorem check_001100101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100101011 :=
  adaptiveCornerCheck_omitted (r:=box_001100101011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9631079216065,9631079216070),
    (9908301040253,9908301040258),
    (9815995952123,9815995952130)⟩,⟨(9509246078619,9509246078626),
    (9629511313651,9629511313660),
    (10000000000000,10000000000000)⟩,⟨(9147194757498,9147194757506),
    (9440428223900,9440428223913),
    (9908301040253,9908301040258)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00110010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110010101 :=
  adaptiveCornerCheck_split box_00110010101 false check_001100101010 check_001100101011

private theorem check_0011001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011001010 :=
  adaptiveCornerCheck_split box_0011001010 true check_00110010100 check_00110010101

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

private def pw111 := cornerPower qLo qHi (25969087/33554432:ℚ) (6661997035988,6661997036009) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (30163391/33554432:ℚ) (8446255534159,8446255534172) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (32751169/33554432:ℚ) (9623239710410,9623239710416) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (21774783/33554432:ℚ) (5039068865148,5039068865174) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw70,pw35,![pw111,pw112,pw113,pw114]⟩

private def pw115 := cornerPower qLo qHi (13866269/16777216:ℚ) (7393125317821,7393125317839) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (15493859/16777216:ℚ) (8815018457322,8815018457333) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (9671965/16777216:ℚ) (4177041212787,4177041212815) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw35,pw35,![pw115,pw115,pw116,pw117]⟩

private def gap13Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw14.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw118 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw119 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (HlawkaLower.criticalCornerPowers.2.2.1.1)

private def shift_0011010 : Fin 3 → ℚ := ![(7838301/16777216:ℚ), (169309/262144:ℚ), (-5597139/4194304:ℚ)]

private def mixed_0011010 : ℚ := (-340257/524288:ℚ)

private def form_0011010 : CornerBilinear := cornerBilinearOf 0 shift_0011010 mixed_0011010

private theorem check_0011010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011010) (cross:=mixed_0011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011010) (ps:=profiles) box_0011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt22 pt16 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw29,pw80,pw119] (by decide +kernel) (gx:=gap9Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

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

private def pw120 := cornerPower qLo qHi (2199391/2097152:ℚ) (10783635311812,10783635311820) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (1675103/2097152:ℚ) (7003676170136,7003676170156) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (1994913/2097152:ℚ) (9238402624935,9238402624943) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw35,pw0,![pw120,pw121,pw122,pw121]⟩

private def pw123 := cornerPower qLo qHi (2423695/2097152:ℚ) (12578006508841,12578006508864) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (1375119/2097152:ℚ) (5122627961265,5122627961291) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (1770609/2097152:ℚ) (7647047337906,7647047337922) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw123,pw124,pw125,pw124]⟩

private def gap14Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw126 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw127 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def shift_00111 : Fin 3 → ℚ := ![(156223/2097152:ℚ), (305083/2097152:ℚ), (-1706525/2097152:ℚ)]

private def mixed_00111 : ℚ := (-2363/2097152:ℚ)

private def form_00111 : CornerBilinear := cornerBilinearOf 0 shift_00111 mixed_00111

private theorem check_00111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111) (cross:=mixed_00111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111) (ps:=profiles) box_00111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt24 pt17 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw126,pw64,pw47,pw127] (by decide +kernel) (gx:=gap5Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_0011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011 :=
  adaptiveCornerCheck_split box_0011 false check_00110 check_00111

private theorem check_001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001 :=
  adaptiveCornerCheck_split box_001 true check_0010 check_0011

private theorem check_00 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_split box_00 true check_000 check_001

private def box_01 : RayRectangle := box_0.half false true

private def box_010 : RayRectangle := box_01.half true false

private def pw128 := cornerPower qLo qHi (178691/524288:ℚ) (1815858305998,1815858306022) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (345597/524288:ℚ) (5165612932472,5165612932498) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (702979/524288:ℚ) (15917707922526,15917707922578) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw19,pw0,![pw128,pw129,pw128,pw130]⟩

private def pw131 := cornerPower qLo qHi (16142851/33554432:ℚ) (3135790322651,3135790322678) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (17411581/33554432:ℚ) (3535295046859,3535295046886) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw19,pw19,![pw131,pw131,pw132,pw132]⟩

private def gap15Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap15 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw133 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw134 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def shift_010 : Fin 3 → ℚ := ![(634365/16777216:ℚ), (746487/4194304:ℚ), (-10801859/16777216:ℚ)]

private def mixed_010 : ℚ := (-468303/4194304:ℚ)

private def form_010 : CornerBilinear := cornerBilinearOf 0 shift_010 mixed_010

private theorem check_010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010) (cross:=mixed_010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010) (ps:=profiles) box_010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt5 pt26 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw133,pw80,pw44,pw134] (by decide +kernel) (gx:=gap1Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def pw135 := cornerPower qLo qHi (3158631/8388608:ℚ) (2126538064805,2126538064830) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (5255783/8388608:ℚ) (4766169051955,4766169051982) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (5229977/8388608:ℚ) (4729131084798,4729131084825) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (3132825/8388608:ℚ) (2099067110047,2099067110072) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw13,pw19,![pw135,pw136,pw137,pw138]⟩

private def pw139 := cornerPower qLo qHi (27188365/33554432:ℚ) (7164519156650,7164519156669) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (18799757/33554432:ℚ) (3992336600026,3992336600054) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (23143283/33554432:ℚ) (5550166892929,5550166892954) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (2022541/33554432:ℚ) (116568025472,116568025479) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw139,pw140,pw141,pw142]⟩

private def gap16Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw65.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw65 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap17Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap17 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01100 : Fin 3 → ℚ := ![(755385/16777216:ℚ), (806997/4194304:ℚ), (-6397153/8388608:ℚ)]

private def mixed_01100 : ℚ := (-14495/131072:ℚ)

private def form_01100 : CornerBilinear := cornerBilinearOf 0 shift_01100 mixed_01100

private theorem check_01100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100) (cross:=mixed_01100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100) (ps:=profiles) box_01100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt17 pt28 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw127,pw17,pw127,pw93] (by decide +kernel) (gx:=gap16Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_01101 : RayRectangle := box_0110.half true true

private def pw143 := cornerPower qLo qHi (42475977/33554432:ℚ) (14530810351390,14530810351430) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (17310153/33554432:ℚ) (3502709641218,3502709641246) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (24632887/33554432:ℚ) (6126934381557,6126934381580) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw143,pw144,pw145,pw144]⟩

private def pw146 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.1)

private def shift_01101 : Fin 3 → ℚ := ![(667433/8388608:ℚ), (652707/4194304:ℚ), (-3488317/4194304:ℚ)]

private def mixed_01101 : ℚ := (-38815/1048576:ℚ)

private def form_01101 : CornerBilinear := cornerBilinearOf 0 shift_01101 mixed_01101

private theorem check_01101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101) (cross:=mixed_01101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101) (ps:=profiles) box_01101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt25 pt29 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw146,pw15,pw64,pw119] (by decide +kernel) (gx:=gap16Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_0110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_split box_0110 true check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half false true

private def pw147 := cornerPower qLo qHi (46306079/33554432:ℚ) (16661627443698,16661627443759) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (12751647/33554432:ℚ) (2157867305833,2157867305858) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (20802785/33554432:ℚ) (4687235286520,4687235286547) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw19,pw0,![pw147,pw148,pw149,pw148]⟩

private def gap18Cap : ℚ := 4*(pw31.cert.values.hi)

private theorem gap18 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_uniform pw31 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap19Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap19 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw150 := cornerPower (2-qHi) (2-qLo) (32/45:ℚ) (8680575036273,8680575036307) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.1)

private def shift_0111 : Fin 3 → ℚ := ![(634365/16777216:ℚ), (685977/4194304:ℚ), (-3346503/4194304:ℚ)]

private def mixed_0111 : ℚ := (-321775/4194304:ℚ)

private def form_0111 : CornerBilinear := cornerBilinearOf 0 shift_0111 mixed_0111

private theorem check_0111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111) (cross:=mixed_0111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111) (ps:=profiles) box_0111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt30 pt27 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw150,pw119,pw44,pw133] (by decide +kernel) (gx:=gap18Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private theorem check_011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 false check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 true check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def pw151 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw152 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pt32 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw151,pw151,pw151,pw152]⟩

private def pw153 := cornerPower qLo qHi (65165707/33554432:ℚ) (28634915342626,28634915342832) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (1943157/33554432:ℚ) (109400126810,109400126816) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw153,pw154,pw154,pw154]⟩

private def gap20Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap20 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw155 := cornerPower (2-qHi) (2-qLo) (32/63:ℚ) (7549181744902,7549181744960) (by decide +kernel)

private def pw156 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.1)

private def pw157 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_1 : Fin 3 → ℚ := ![(-1315423/33554432:ℚ), (3232575/33554432:ℚ), (-24187871/33554432:ℚ)]

private def mixed_1 : ℚ := (-7397399/33554432:ℚ)

private def form_1 : CornerBilinear := cornerBilinearOf 0 shift_1 mixed_1

private theorem check_1 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1) (cross:=mixed_1)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1) (ps:=profiles) box_1 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt31 pt32 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw155,pw156,pw30,pw157] (by decide +kernel) (gx:=gap19Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_root : AdaptiveCornerCheck 0 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 6 → Fin 4 → ℚ := ![![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)], ![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)], ![(3975432039/8388608000:ℚ), (106009687/262144000:ℚ), (1020865977/8388608000:ℚ)], ![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)], ![(3974543759/8388608000:ℚ), (348585287/838860800:ℚ), (928211371/8388608000:ℚ)], ![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)], ![(406717747/838860800:ℚ), (3393192299/8388608000:ℚ), (928238231/8388608000:ℚ)]]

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


end HlawkaExplicitHighZeroBox1001111Ray0
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaExplicitHighZeroBox11001100Ray0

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

private def pw1 := cornerPower qLo qHi (5412309/8388608:ℚ) (4993097414628,4993097414655) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (11364907/8388608:ℚ) (16181489376758,16181489376813) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw1,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (HlawkaLower.criticalCornerPowers.1.1)

private def pw4 := cornerPower qLo qHi (3916241/16777216:ℚ) (996645415692,996645415710) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (21249583/16777216:ℚ) (14543385606520,14543385606560) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (12304849/16777216:ℚ) (6117795157656,6117795157679) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (15768337/33554432:ℚ) (3021268764713,3021268764741) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (34563311/33554432:ℚ) (10480723215709,10480723215715) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (32545553/33554432:ℚ) (9527658725647,9527658725653) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw8,pw7,pw9]⟩

private def pw10 := cornerPower qLo qHi (1197445/16777216:ℚ) (152369149276,152369149283) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (15579771/16777216:ℚ) (8892614517149,8892614517159) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (9586053/16777216:ℚ) (4118387472707,4118387472734) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw12,pw12]⟩

private def pw13 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (HlawkaLower.criticalCornerPowers.1.2.2.2.1)

private def pw14 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.1)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (HlawkaLower.criticalCornerPowers.2.2.1.1)

private def pw16 := cornerPower (2-qHi) (2-qLo) (8/11:ℚ) (8761918193088,8761918193121) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw17 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw18 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.1)

private def shift_0000 : Fin 3 → ℚ := ![(402187/8388608:ℚ), (3394323/8388608:ℚ), (-1135383/2097152:ℚ)]

private def mixed_0000 : ℚ := (443307/4194304:ℚ)

private def form_0000 : CornerBilinear := cornerBilinearOf 0 shift_0000 mixed_0000

private theorem check_0000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000) (cross:=mixed_0000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000) (ps:=profiles) box_0000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw16,pw17,pw18] (by decide +kernel) (gx:=gap0Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_0001 : RayRectangle := box_000.half true true

private def pw19 := cornerPower qLo qHi (0:ℚ) (0,0) (HlawkaLower.criticalCornerPowers.1.2.2.1)

private def pw20 := cornerPower qLo qHi (1527561/16777216:ℚ) (224127791580,224127791589) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (18304777/16777216:ℚ) (11481065298954,11481065298968) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (15249655/16777216:ℚ) (8595826659182,8595826659193) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw19,![pw20,pw21,pw22,pw20]⟩

private def pw23 := cornerPower qLo qHi (2234667/8388608:ℚ) (1228783478346,1228783478367) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (6428971/8388608:ℚ) (6559338835750,6559338835772) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (6153941/8388608:ℚ) (6120185396787,6120185396810) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (1959637/8388608:ℚ) (997869076411,997869076429) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw19,![pw23,pw24,pw25,pw26]⟩

private def gap1Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw27 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw28 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.1)

private def pw29 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.1)

private def pw30 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0001 : Fin 3 → ℚ := ![(977501/8388608:ℚ), (1252531/4194304:ℚ), (-423863/1048576:ℚ)]

private def mixed_0001 : ℚ := (-222977/2097152:ℚ)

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

private def box_00100 : RayRectangle := box_0010.half true false

private def box_001000 : RayRectangle := box_00100.half false false

private def box_0010000 : RayRectangle := box_001000.half true false

private def pw31 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.1)

private def pw32 := cornerPower qLo qHi (3073569/16777216:ℚ) (678829500974,678829500989) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (17753633/16777216:ℚ) (10938009994683,10938009994693) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (15800799/16777216:ℚ) (9093398704066,9093398704075) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw0,pw31,![pw32,pw33,pw34,pw32]⟩

private def pw35 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw36 := cornerPower qLo qHi (2942835/16777216:ℚ) (633638101587,633638101601) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (15525747/16777216:ℚ) (8843790531628,8843790531638) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (13834381/16777216:ℚ) (7366196182057,7366196182075) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (1251469/16777216:ℚ) (163407539385,163407539392) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw35,pw19,![pw36,pw37,pw38,pw39]⟩

private def pw40 := cornerPower qLo qHi (9018707/33554432:ℚ) (1246268159172,1246268159192) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (29990227/33554432:ℚ) (8369531710727,8369531710740) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (28730029/33554432:ℚ) (7819007177756,7819007177772) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (630099/33554432:ℚ) (18357523425,18357523429) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw35,pw31,![pw40,pw41,pw42,pw43]⟩

private def gap2Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw17.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw44 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.1)

private def gap3Cap : ℚ := 4*(pw44.cert.values.hi)

private theorem gap3 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_uniform pw44 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw45 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw46 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.1)

private def pw47 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (HlawkaLower.criticalCornerPowers.2.1.1)

private def shift_0010000 : Fin 3 → ℚ := ![(1199951/8388608:ℚ), (340939/1048576:ℚ), (-289737/524288:ℚ)]

private def mixed_0010000 : ℚ := (-41021/524288:ℚ)

private def form_0010000 : CornerBilinear := cornerBilinearOf 0 shift_0010000 mixed_0010000

private theorem check_0010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010000) (cross:=mixed_0010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010000) (ps:=profiles) box_0010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt6 pt7 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw45,pw46,pw47] (by decide +kernel) (gx:=gap2Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_0010001 : RayRectangle := box_001000.half true true

private def pw48 := cornerPower qLo qHi (2352623/8388608:ℚ) (1333161211641,1333161211662) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (8644079/8388608:ℚ) (10486974266823,10486974266830) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (8133137/8388608:ℚ) (9521625172786,9521625172792) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw48,pw49,pw50,pw48]⟩

private def pw51 := cornerPower qLo qHi (6157119/16777216:ℚ) (2041731845056,2041731845081) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (14545727/16777216:ℚ) (7975482189259,7975482189274) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (14814401/16777216:ℚ) (8210229243291,8210229243304) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (1962815/16777216:ℚ) (333478398326,333478398337) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw35,pw13,![pw51,pw52,pw53,pw54]⟩

private def pw55 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap4Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw55.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw55 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw56 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw57 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.1)

private def shift_0010001 : Fin 3 → ℚ := ![(316983/2097152:ℚ), (42341/131072:ℚ), (-647455/1048576:ℚ)]

private def mixed_0010001 : ℚ := (-32177/524288:ℚ)

private def form_0010001 : CornerBilinear := cornerBilinearOf 0 shift_0010001 mixed_0010001

private theorem check_0010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010001) (cross:=mixed_0010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010001) (ps:=profiles) box_0010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt9 pt8 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw56,pw57,pw18,pw27] (by decide +kernel) (gx:=gap2Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private theorem check_001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000 :=
  adaptiveCornerCheck_split box_001000 true check_0010000 check_0010001

private def box_001001 : RayRectangle := box_00100.half false true

private def pw58 := cornerPower qLo qHi (15724707/33554432:ℚ) (3008029741902,3008029741930) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (24113315/33554432:ℚ) (5923372164165,5923372164189) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (26218333/33554432:ℚ) (6763624424696,6763624424717) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (1052509/33554432:ℚ) (41397176848,41397176853) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw58,pw59,pw60,pw61]⟩

private def gap5Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap6Cap : ℚ := 4*(pw31.cert.values.hi)

private theorem gap6 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_uniform pw31 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw62 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.1)

private def pw63 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw64 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_001001 : Fin 3 → ℚ := ![(216569/2097152:ℚ), (570653/2097152:ℚ), (-3306677/4194304:ℚ)]

private def mixed_001001 : ℚ := (-357471/1048576:ℚ)

private def form_001001 : CornerBilinear := cornerBilinearOf 0 shift_001001 mixed_001001

private theorem check_001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001001) (cross:=mixed_001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001001) (ps:=profiles) box_001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt10 pt5 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw29,pw63,pw64] (by decide +kernel) (gx:=gap5Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_00100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100 :=
  adaptiveCornerCheck_split box_00100 false check_001000 check_001001

private def box_00101 : RayRectangle := box_0010.half true true

private def box_001010 : RayRectangle := box_00101.half false false

private def box_0010100 : RayRectangle := box_001010.half false false

private def box_00101000 : RayRectangle := box_0010100.half true false

private theorem check_00101000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101000 :=
  adaptiveCornerCheck_omitted (r:=box_00101000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(1582545579396,1582545579418),
    (4444444444440,4444444444509),
    (5634096291049,5634096291111)⟩,⟨(1111111111109,1111111111128),
    (2962962962958,2962962963027),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00101001 : RayRectangle := box_0010100.half true true

private theorem check_00101001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101001 :=
  adaptiveCornerCheck_omitted (r:=box_00101001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010100 :=
  adaptiveCornerCheck_split box_0010100 true check_00101000 check_00101001

private def box_0010101 : RayRectangle := box_001010.half false true

private def pw65 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.1)

private def pw66 := cornerPower qLo qHi (10716397/33554432:ℚ) (1638069593816,1638069593839) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (31687917/33554432:ℚ) (9132798073566,9132798073574) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (31226643/33554432:ℚ) (8922985563684,8922985563694) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (6522093/33554432:ℚ) (745618151688,745618151704) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw65,pw13,![pw66,pw67,pw68,pw69]⟩

private def pw70 := cornerPower qLo qHi (17815275/33554432:ℚ) (3666088067877,3666088067904) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (30398187/33554432:ℚ) (8550698770191,8550698770203) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (32516373/33554432:ℚ) (9514122895380,9514122895386) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (13620971/33554432:ℚ) (2395636341142,2395636341168) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw65,pw3,![pw70,pw71,pw72,pw73]⟩

private def pw74 := cornerPower qLo qHi (599099/1048576:ℚ) (4118068118238,4118068118265) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (861243/1048576:ℚ) (7320261326106,7320261326124) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (973765/1048576:ℚ) (8893038808378,8893038808388) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (336955/1048576:ℚ) (1654127932025,1654127932048) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw35,pw3,![pw74,pw75,pw76,pw77]⟩

private def gap7Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw17.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap8Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw64.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw64 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw78 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def shift_0010101 : Fin 3 → ℚ := ![(140587/8388608:ℚ), (257363/2097152:ℚ), (-605469/2097152:ℚ)]

private def mixed_0010101 : ℚ := (60487/131072:ℚ)

private def form_0010101 : CornerBilinear := cornerBilinearOf 0 shift_0010101 mixed_0010101

private theorem check_0010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010101) (cross:=mixed_0010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010101) (ps:=profiles) box_0010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt13 pt10 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw30,pw46,pw18,pw78] (by decide +kernel) (gx:=gap7Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001010 :=
  adaptiveCornerCheck_split box_001010 false check_0010100 check_0010101

private def box_001011 : RayRectangle := box_00101.half false true

private def pw79 := cornerPower qLo qHi (22618083/33554432:ℚ) (5351866576525,5351866576551) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (27713565/33554432:ℚ) (7385110262384,7385110262402) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (5840867/33554432:ℚ) (626010246484,626010246499) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw79,pw79,pw80,pw81]⟩

private def pw82 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.1)

private def pw83 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw84 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_001011 : Fin 3 → ℚ := ![(1197839/16777216:ℚ), (820281/4194304:ℚ), (-692991/1048576:ℚ)]

private def mixed_001011 : ℚ := (-18223/524288:ℚ)

private def form_001011 : CornerBilinear := cornerBilinearOf 0 shift_001011 mixed_001011

private theorem check_001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001011) (cross:=mixed_001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001011) (ps:=profiles) box_001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt14 pt11 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw83,pw29,pw84] (by decide +kernel) (gx:=gap5Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_00101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101 :=
  adaptiveCornerCheck_split box_00101 false check_001010 check_001011

private theorem check_0010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_split box_0010 true check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private def box_001100 : RayRectangle := box_00110.half true false

private def box_0011000 : RayRectangle := box_001100.half false false

private def box_00110000 : RayRectangle := box_0011000.half true false

private theorem check_00110000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110000 :=
  adaptiveCornerCheck_omitted (r:=box_00110000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(4017478628693,4017478628721),
    (6666666666663,6666666666715),
    (7596218781107,7596218781148)⟩,⟨(3333333333331,3333333333358),
    (5634096291049,5634096291111),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00110001 : RayRectangle := box_0011000.half true true

private theorem check_00110001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110001 :=
  adaptiveCornerCheck_omitted (r:=box_00110001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(5521833861285,5521833861310),
    (7596218781107,7596218781148),
    (8451144436577,8451144436606)⟩,⟨(4747636738191,4747636738218),
    (6666666666663,6666666666715),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0011000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011000 :=
  adaptiveCornerCheck_split box_0011000 true check_00110000 check_00110001

private def box_0011001 : RayRectangle := box_001100.half false true

private def box_00110010 : RayRectangle := box_0011001.half true false

private theorem check_00110010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110010 :=
  adaptiveCornerCheck_omitted (r:=box_00110010) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(4017478628693,4017478628721),
    (6666666666663,6666666666715),
    (7596218781107,7596218781148)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00110011 : RayRectangle := box_0011001.half true true

private theorem check_00110011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110011 :=
  adaptiveCornerCheck_omitted (r:=box_00110011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(5521833861285,5521833861310),
    (7596218781107,7596218781148),
    (8451144436577,8451144436606)⟩,⟨(3333333333331,3333333333358),
    (5634096291049,5634096291111),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0011001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011001 :=
  adaptiveCornerCheck_split box_0011001 true check_00110010 check_00110011

private theorem check_001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100 :=
  adaptiveCornerCheck_split box_001100 false check_0011000 check_0011001

private def box_001101 : RayRectangle := box_00110.half true true

private def box_0011010 : RayRectangle := box_001101.half false false

private def box_00110100 : RayRectangle := box_0011010.half false false

private def box_001101000 : RayRectangle := box_00110100.half true false

private theorem check_001101000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001101000 :=
  adaptiveCornerCheck_omitted (r:=box_001101000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(7195706193738,7195706193757),
    (8451144436577,8451144436606),
    (9248618931175,9248618931191)⟩,⟨(6762016379352,6762016379372),
    (8031758343689,8031758343724),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001101001 : RayRectangle := box_00110100.half true true

private def pw85 := cornerPower qLo qHi (28095139/33554432:ℚ) (7546919926110,7546919926127) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (32289443/33554432:ℚ) (9409098712200,9409098712207) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (34819421/33554432:ℚ) (10604079331759,10604079331767) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw0,pw65,![pw85,pw86,pw87,pw85]⟩

private def pw88 := cornerPower qLo qHi (15843551/16777216:ℚ) (9132425781743,9132425781752) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (17710881/16777216:ℚ) (10896292289012,10896292289021) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw88,pw88,pw89,pw88]⟩

private def pw90 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw91 := cornerPower qLo qHi (1806113/2097152:ℚ) (7891502954210,7891502954225) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (1937185/2097152:ℚ) (8818283890695,8818283890706) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (2126047/2097152:ℚ) (10219257827806,10219257827810) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (1675041/2097152:ℚ) (7003265313297,7003265313317) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw90,pw65,![pw91,pw92,pw93,pw94]⟩

private def pw95 := cornerPower qLo qHi (32529379/33554432:ℚ) (9520155157472,9520155157478) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (30432227/33554432:ℚ) (8565879919904,8565879919916) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (34579485/33554432:ℚ) (10488497703321,10488497703328) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw90,pw0,![pw95,pw96,pw97,pw96]⟩

private def pw98 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.1)

private def gap9Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-15/16:ℚ) pw29.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw29 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap10Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw83.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw83 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001101001 : Fin 3 → ℚ := ![(2709605/8388608:ℚ), (523163/1048576:ℚ), (-2128539/2097152:ℚ)]

private def mixed_001101001 : ℚ := (-4951/16384:ℚ)

private def form_001101001 : CornerBilinear := cornerBilinearOf 0 shift_001101001 mixed_001101001

private theorem check_001101001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001101001) (cross:=mixed_001101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001101001) (ps:=profiles) box_001101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt17 pt18 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw46,pw57,pw46] (by decide +kernel) (gx:=gap9Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_00110100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110100 :=
  adaptiveCornerCheck_split box_00110100 true check_001101000 check_001101001

private def box_00110101 : RayRectangle := box_0011010.half false true

private def box_001101010 : RayRectangle := box_00110101.half true false

private theorem check_001101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001101010 :=
  adaptiveCornerCheck_omitted (r:=box_001101010) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(7195706193738,7195706193757),
    (8451144436577,8451144436606),
    (9248618931175,9248618931191)⟩,⟨(5924903518724,5924903518747),
    (7596218781107,7596218781148),
    (8856253776909,8856253776931)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001101011 : RayRectangle := box_00110101.half true true

private theorem check_001101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001101011 :=
  adaptiveCornerCheck_omitted (r:=box_001101011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(9027666856548,9027666856557),
    (9248618931175,9248618931191),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00110101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110101 :=
  adaptiveCornerCheck_split box_00110101 true check_001101010 check_001101011

private theorem check_0011010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011010 :=
  adaptiveCornerCheck_split box_0011010 false check_00110100 check_00110101

private def box_0011011 : RayRectangle := box_001101.half false true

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
  adaptiveCornerCheck_split box_001101 false check_0011010 check_0011011

private theorem check_00110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_split box_00110 true check_001100 check_001101

private def box_00111 : RayRectangle := box_0011.half false true

private def box_001110 : RayRectangle := box_00111.half true false

private def pw99 := cornerPower qLo qHi (26602419/33554432:ℚ) (6921340148092,6921340148113) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (32117837/33554432:ℚ) (9329964764879,9329964764887) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (18213811/33554432:ℚ) (3796922047309,3796922047337) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw35,pw35,![pw99,pw99,pw100,pw101]⟩

private def pw102 := cornerPower qLo qHi (7439165/8388608:ℚ) (8266455033004,8266455033017) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (5342013/8388608:ℚ) (4890701852838,4890701852865) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (7240899/8388608:ℚ) (7919996696205,7919996696220) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (3244861/8388608:ℚ) (2219283534987,2219283535012) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw3,pw35,![pw102,pw103,pw104,pw105]⟩

private def gap11Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw14.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw106 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw107 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.1)

private def shift_001110 : Fin 3 → ℚ := ![(371761/16777216:ℚ), (162041/4194304:ℚ), (-2358925/4194304:ℚ)]

private def mixed_001110 : ℚ := (146337/524288:ℚ)

private def form_001110 : CornerBilinear := cornerBilinearOf 0 shift_001110 mixed_001110

private theorem check_001110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001110) (cross:=mixed_001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001110) (ps:=profiles) box_001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt20 pt15 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw63,pw106,pw46,pw107] (by decide +kernel) (gx:=gap5Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_001111 : RayRectangle := box_00111.half true true

private def box_0011110 : RayRectangle := box_001111.half false false

private theorem check_0011110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011110 :=
  adaptiveCornerCheck_omitted (r:=box_0011110) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(4017478628693,4017478628721),
    (5634096291049,5634096291111),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0011111 : RayRectangle := box_001111.half false true

private theorem check_0011111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111 :=
  adaptiveCornerCheck_omitted (r:=box_0011111) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩,⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(2697513854924,2697513854951),
    (4444444444440,4444444444509),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111 :=
  adaptiveCornerCheck_split box_001111 false check_0011110 check_0011111

private theorem check_00111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111 :=
  adaptiveCornerCheck_split box_00111 true check_001110 check_001111

private theorem check_0011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011 :=
  adaptiveCornerCheck_split box_0011 false check_00110 check_00111

private theorem check_001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001 :=
  adaptiveCornerCheck_split box_001 true check_0010 check_0011

private theorem check_00 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_split box_00 true check_000 check_001

private def box_01 : RayRectangle := box_0.half false true

private def box_010 : RayRectangle := box_01.half true false

private def pw108 := cornerPower qLo qHi (1294197/4194304:ℚ) (1551042924004,1551042924026) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (2900107/4194304:ℚ) (5572066418014,5572066418039) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (5488501/4194304:ℚ) (15314889286171,15314889286217) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw19,pw0,![pw108,pw109,pw108,pw110]⟩

private def pw111 := cornerPower qLo qHi (1937817/4194304:ℚ) (2940948053313,2940948053341) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (2256487/4194304:ℚ) (3743563392841,3743563392869) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw19,pw19,![pw111,pw111,pw112,pw112]⟩

private def gap12Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap12 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw113 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.1)

private def pw114 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.1)

private def shift_010 : Fin 3 → ℚ := ![(159335/2097152:ℚ), (456185/2097152:ℚ), (-567431/1048576:ℚ)]

private def mixed_010 : ℚ := (-1149107/8388608:ℚ)

private def form_010 : CornerBilinear := cornerBilinearOf 0 shift_010 mixed_010

private theorem check_010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010) (cross:=mixed_010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010) (ps:=profiles) box_010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt5 pt22 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw14,pw113,pw17,pw114] (by decide +kernel) (gx:=gap1Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def pw115 := cornerPower qLo qHi (6070915/16777216:ℚ) (1996610501150,1996610501175) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (10265219/16777216:ℚ) (4590347805428,4590347805455) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (10706301/16777216:ℚ) (4906872880794,4906872880821) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (6511997/16777216:ℚ) (2231368877523,2231368877548) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw13,pw19,![pw115,pw116,pw117,pw118]⟩

private def pw119 := cornerPower qLo qHi (3275193/4194304:ℚ) (6756761063187,6756761063207) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (2226617/4194304:ℚ) (3665325211293,3665325211321) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (3016263/4194304:ℚ) (5929910155551,5929910155575) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (129465/4194304:ℚ) (40355451403,40355451408) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw119,pw120,pw121,pw122]⟩

private def gap13Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw64.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw64 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap14Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap14 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw123 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.1)

private def shift_01100 : Fin 3 → ℚ := ![(44757/524288:ℚ), (495571/2097152:ℚ), (-6051405/8388608:ℚ)]

private def mixed_01100 : ℚ := (-380299/2097152:ℚ)

private def form_01100 : CornerBilinear := cornerBilinearOf 0 shift_01100 mixed_01100

private theorem check_01100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100) (cross:=mixed_01100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100) (ps:=profiles) box_01100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt15 pt24 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw123,pw123,pw106,pw78] (by decide +kernel) (gx:=gap13Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_01101 : RayRectangle := box_0110.half true true

private def pw124 := cornerPower qLo qHi (18702415/16777216:ℚ) (11878867382770,11878867382787) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (10313807/16777216:ℚ) (4624832454687,4624832454714) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (14852017/16777216:ℚ) (8243295504220,8243295504233) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw124,pw125,pw126,pw125]⟩

private def pw127 := cornerPower qLo qHi (41096193/33554432:ℚ) (13789821473621,13789821473654) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (15930369/33554432:ℚ) (3070623032325,3070623032352) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (26012671/33554432:ℚ) (6679726961562,6679726961584) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw127,pw128,pw129,pw128]⟩

private def gap15Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw130 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw131 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.1)

private def shift_01101 : Fin 3 → ℚ := ![(997381/8388608:ℚ), (718745/4194304:ℚ), (-6613943/8388608:ℚ)]

private def mixed_01101 : ℚ := (-53951/1048576:ℚ)

private def form_01101 : CornerBilinear := cornerBilinearOf 0 shift_01101 mixed_01101

private theorem check_01101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101) (cross:=mixed_01101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101) (ps:=profiles) box_01101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt26 pt25 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw130,pw82,pw63,pw131] (by decide +kernel) (gx:=gap13Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_0110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_split box_0110 true check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half false true

private def pw132 := cornerPower qLo qHi (5619291/4194304:ℚ) (15897341436798,15897341436851) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (1424987/4194304:ℚ) (1806724412971,1806724412994) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (2769317/4194304:ℚ) (5179066607539,5179066607565) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw19,pw0,![pw132,pw133,pw134,pw133]⟩

private def gap16Cap : ℚ := 4*(pw31.cert.values.hi)

private theorem gap16 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_uniform pw31 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap17Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap17 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw135 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def shift_0111 : Fin 3 → ℚ := ![(159335/2097152:ℚ), (416799/2097152:ℚ), (-792161/1048576:ℚ)]

private def mixed_0111 : ℚ := (-497429/4194304:ℚ)

private def form_0111 : CornerBilinear := cornerBilinearOf 0 shift_0111 mixed_0111

private theorem check_0111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111) (cross:=mixed_0111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111) (ps:=profiles) box_0111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt27 pt23 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw135,pw131,pw123,pw107] (by decide +kernel) (gx:=gap16Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private theorem check_011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 false check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 true check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def pw136 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw137 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pt29 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw136,pw136,pw136,pw137]⟩

private def pw138 := cornerPower qLo qHi (64319673/33554432:ℚ) (28047928510561,28047928510759) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (2789191/33554432:ℚ) (194003678955,194003678963) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw138,pw139,pw139,pw139]⟩

private def gap18Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap18 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw140 := cornerPower (2-qHi) (2-qLo) (16/31:ℚ) (7599480737076,7599480737133) (by decide +kernel)

private def pw141 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.1)

private def pw142 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_1 : Fin 3 → ℚ := ![(-65395/2097152:ℚ), (1904753/16777216:ℚ), (-169949/262144:ℚ)]

private def mixed_1 : ℚ := (-2246441/8388608:ℚ)

private def form_1 : CornerBilinear := cornerBilinearOf 0 shift_1 mixed_1

private theorem check_1 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1) (cross:=mixed_1)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1) (ps:=profiles) box_1 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt28 pt29 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw140,pw141,pw82,pw142] (by decide +kernel) (gx:=gap17Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private theorem check_root : AdaptiveCornerCheck 0 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 10 → Fin 4 → ℚ := ![![(2179/15840:ℚ), (2059/5280:ℚ), (1871/3960:ℚ), (0:ℚ)], ![(2179/16000:ℚ), (6177/16000:ℚ), (1871/4000:ℚ), (1/100:ℚ)], ![(133/990:ℚ), (173/440:ℚ), (1871/3960:ℚ), (0:ℚ)], ![(133/1000:ℚ), (1557/4000:ℚ), (1871/4000:ℚ), (1/100:ℚ)], ![(247/1980:ℚ), (173/440:ℚ), (1909/3960:ℚ), (0:ℚ)], ![(247/2000:ℚ), (1557/4000:ℚ), (1909/4000:ℚ), (1/100:ℚ)], ![(2179/15840:ℚ), (5999/15840:ℚ), (1277/2640:ℚ), (0:ℚ)], ![(2179/16000:ℚ), (5999/16000:ℚ), (3831/8000:ℚ), (1/100:ℚ)], ![(247/1980:ℚ), (3101/7920:ℚ), (1277/2640:ℚ), (0:ℚ)], ![(247/2000:ℚ), (3101/8000:ℚ), (3831/8000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 10 → Fin 3 → ℚ := ![![(1871/3960:ℚ), (2059/5280:ℚ), (2179/15840:ℚ)], ![(1937395441/4194304000:ℚ), (3295396141/8388608000:ℚ), (1218420977/8388608000:ℚ)], ![(1871/3960:ℚ), (173/440:ℚ), (133/990:ℚ)], ![(3876110747/8388608000:ℚ), (3320356039/8388608000:ℚ), (596070607/4194304000:ℚ)], ![(1909/3960:ℚ), (173/440:ℚ), (247/1980:ℚ)], ![(1980851259/4194304000:ℚ), (414196993/1048576000:ℚ), (556664769/4194304000:ℚ)], ![(1277/2640:ℚ), (5999/15840:ℚ), (2179/15840:ℚ)], ![(992209529/2097152000:ℚ), (1600554811/4194304000:ℚ), (609330131/4194304000:ℚ)], ![(1277/2640:ℚ), (3101/7920:ℚ), (247/1980:ℚ)], ![(994005829/2097152000:ℚ), (3299242381/8388608000:ℚ), (1113342303/8388608000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 10, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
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


end HlawkaExplicitHighZeroBox11001100Ray0
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaExplicitHighZeroBox1100111Ray0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(397/2640:ℚ), (2987/7920:ℚ), (1871/3960:ℚ), (0:ℚ)],![(1871/3960:ℚ), (2987/7920:ℚ), (397/2640:ℚ)]⟩,
  ⟨![(1191/8000:ℚ), (2987/8000:ℚ), (1871/4000:ℚ), (1/100:ℚ)],![(1940317701/4194304000:ℚ), (1592384681/4194304000:ℚ), (330800809/2097152000:ℚ)]⟩,
  ⟨![(2179/15840:ℚ), (2059/5280:ℚ), (1871/3960:ℚ), (0:ℚ)],![(1871/3960:ℚ), (2059/5280:ℚ), (2179/15840:ℚ)]⟩,
  ⟨![(2179/16000:ℚ), (6177/16000:ℚ), (1871/4000:ℚ), (1/100:ℚ)],![(3884035197/8388608000:ℚ), (821607689/2097152000:ℚ), (1218142047/8388608000:ℚ)]⟩,
  ⟨![(2179/15840:ℚ), (2987/7920:ℚ), (7687/15840:ℚ), (0:ℚ)],![(7687/15840:ℚ), (2987/7920:ℚ), (2179/15840:ℚ)]⟩,
  ⟨![(2179/16000:ℚ), (2987/8000:ℚ), (7687/16000:ℚ), (1/100:ℚ)],![(124621213/262144000:ℚ), (397820329/1048576000:ℚ), (152270819/1048576000:ℚ)]⟩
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

private def box_00 : RayRectangle := box_0.half true false

private def box_000 : RayRectangle := box_00.half false false

private def box_0000 : RayRectangle := box_000.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.1)

private def pw1 := cornerPower qLo qHi (21311823/33554432:ℚ) (4870319650800,4870319650827) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (45797041/33554432:ℚ) (16372261199643,16372261199700) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw1,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (HlawkaLower.criticalCornerPowers.1.1)

private def pw4 := cornerPower qLo qHi (3789195/16777216:ℚ) (945888881432,945888881450) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (21376629/16777216:ℚ) (14681440957664,14681440957705) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (12177803/16777216:ℚ) (6017983041367,6017983041390) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (15519473/33554432:ℚ) (2946042286461,2946042286489) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (34812175/33554432:ℚ) (10600581955893,10600581955900) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (32296689/33554432:ℚ) (9412445539445,9412445539452) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw8,pw7,pw9]⟩

private def pw10 := cornerPower qLo qHi (2243485/33554432:ℚ) (137386386723,137386386730) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (31310947/33554432:ℚ) (8961197120451,8961197120461) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (19020701/33554432:ℚ) (4066958102001,4066958102028) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw12,pw12]⟩

private def pw13 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (HlawkaLower.criticalCornerPowers.1.2.2.2.1)

private def pw14 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.1)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (HlawkaLower.criticalCornerPowers.2.2.1.1)

private def pw16 := cornerPower (2-qHi) (2-qLo) (8/11:ℚ) (8761918193088,8761918193121) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw17 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw18 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.1)

private def shift_0000 : Fin 3 → ℚ := ![(867253/16777216:ℚ), (877787/2097152:ℚ), (-4429935/8388608:ℚ)]

private def mixed_0000 : ℚ := (457445/4194304:ℚ)

private def form_0000 : CornerBilinear := cornerBilinearOf 0 shift_0000 mixed_0000

private theorem check_0000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000) (cross:=mixed_0000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000) (ps:=profiles) box_0000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw16,pw17,pw18] (by decide +kernel) (gx:=gap0Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_0001 : RayRectangle := box_000.half true true

private def pw19 := cornerPower qLo qHi (0:ℚ) (0,0) (HlawkaLower.criticalCornerPowers.1.2.2.1)

private def pw20 := cornerPower qLo qHi (198469/2097152:ℚ) (238285651232,238285651241) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (2295621/2097152:ℚ) (11540959612254,11540959612268) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (1898683/2097152:ℚ) (8542114049720,8542114049732) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw19,![pw20,pw21,pw22,pw20]⟩

private def pw23 := cornerPower qLo qHi (2249489/8388608:ℚ) (1241726309174,1241726309195) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (6443793/8388608:ℚ) (6583323688649,6583323688671) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (6139119/8388608:ℚ) (6096838406591,6096838406614) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (1944815/8388608:ℚ) (985933018907,985933018925) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw19,![pw23,pw24,pw25,pw26]⟩

private def gap1Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw27 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw28 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.1)

private def pw29 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw30 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0001 : Fin 3 → ℚ := ![(244601/2097152:ℚ), (641539/2097152:ℚ), (-835095/2097152:ℚ)]

private def mixed_0001 : ℚ := (-487547/4194304:ℚ)

private def form_0001 : CornerBilinear := cornerBilinearOf 0 shift_0001 mixed_0001

private theorem check_0001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001) (cross:=mixed_0001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001) (ps:=profiles) box_0001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt3 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw28,pw29,pw30] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private theorem check_000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_split box_000 true check_0000 check_0001

private def box_001 : RayRectangle := box_00.half false true

private def pw31 := cornerPower qLo qHi (10188047/33554432:ℚ) (1511924042620,1511924042642) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (23366385/33554432:ℚ) (5635207174867,5635207174892) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (43742479/33554432:ℚ) (15223481365315,15223481365361) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw19,pw0,![pw31,pw32,pw31,pw33]⟩

private def pw34 := cornerPower qLo qHi (1937817/4194304:ℚ) (2940948053313,2940948053341) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (2256487/4194304:ℚ) (3743563392841,3743563392869) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw19,pw19,![pw34,pw34,pw35,pw35]⟩

private def gap2Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap2 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw36 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.1)

private def pw37 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.1)

private def pw38 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.1)

private def shift_001 : Fin 3 → ℚ := ![(159335/2097152:ℚ), (471007/2097152:ℚ), (-8913367/16777216:ℚ)]

private def mixed_001 : ℚ := (-586577/4194304:ℚ)

private def form_001 : CornerBilinear := cornerBilinearOf 0 shift_001 mixed_001

private theorem check_001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001) (cross:=mixed_001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001) (ps:=profiles) box_001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt5 pt6 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw36,pw37,pw17,pw38] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private theorem check_00 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_split box_00 false check_000 check_001

private def box_01 : RayRectangle := box_0.half true true

private def box_010 : RayRectangle := box_01.half false false

private def box_0100 : RayRectangle := box_010.half true false

private def box_01000 : RayRectangle := box_0100.half true false

private def box_010000 : RayRectangle := box_01000.half false false

private def box_0100000 : RayRectangle := box_010000.half true false

private def pw39 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.1)

private def pw40 := cornerPower qLo qHi (6254317/33554432:ℚ) (697684227943,697684227958) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (35614445/33554432:ℚ) (10990386059519,10990386059529) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (31494419/33554432:ℚ) (9044565563262,9044565563271) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw0,pw39,![pw40,pw41,pw42,pw40]⟩

private def pw43 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw44 := cornerPower qLo qHi (5975145/33554432:ℚ) (648973278781,648973278796) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (31140969/33554432:ℚ) (8884214818121,8884214818131) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (27579287/33554432:ℚ) (7328476926940,7328476926958) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (2413463/33554432:ℚ) (154246284036,154246284043) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw43,pw19,![pw44,pw45,pw46,pw47]⟩

private def pw48 := cornerPower qLo qHi (9091413/33554432:ℚ) (1262229822398,1262229822419) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (30062933/33554432:ℚ) (8401714107310,8401714107323) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (28657323/33554432:ℚ) (7787668324052,7787668324068) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (702805/33554432:ℚ) (21826424894,21826424898) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw43,pw39,![pw48,pw49,pw50,pw51]⟩

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw17.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw52 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.1)

private def gap4Cap : ℚ := 4*(pw52.cert.values.hi)

private theorem gap4 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_uniform pw52 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw53 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.1)

private def pw54 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (HlawkaLower.criticalCornerPowers.2.1.1)

private def shift_0100000 : Fin 3 → ℚ := ![(600787/4194304:ℚ), (1394663/4194304:ℚ), (-1131481/2097152:ℚ)]

private def mixed_0100000 : ℚ := (-37455/524288:ℚ)

private def form_0100000 : CornerBilinear := cornerBilinearOf 0 shift_0100000 mixed_0100000

private theorem check_0100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0100000) (cross:=mixed_0100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0100000) (ps:=profiles) box_0100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt8 pt9 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw53,pw18,pw54] (by decide +kernel) (gx:=gap3Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_0100001 : RayRectangle := box_010000.half true true

private def pw55 := cornerPower qLo qHi (9501843/33554432:ℚ) (1353731117380,1353731117402) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (34667667/33554432:ℚ) (10530922267759,10530922267766) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (32441197/33554432:ℚ) (9479283468488,9479283468495) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw55,pw56,pw57,pw55]⟩

private def pw58 := cornerPower qLo qHi (6186461/16777216:ℚ) (2057174941132,2057174941157) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (14575069/16777216:ℚ) (8000996644987,8000996645002) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (14785059/16777216:ℚ) (8184470292885,8184470292899) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (1992157/16777216:ℚ) (341414146416,341414146427) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw43,pw13,![pw58,pw59,pw60,pw61]⟩

private def pw62 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap5Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw62.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw62 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw63 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw64 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (HlawkaLower.criticalCornerPowers.2.1.2.2.1)

private def shift_0100001 : Fin 3 → ℚ := ![(2557973/16777216:ℚ), (1391191/4194304:ℚ), (-643153/1048576:ℚ)]

private def mixed_0100001 : ℚ := (-33983/524288:ℚ)

private def form_0100001 : CornerBilinear := cornerBilinearOf 0 shift_0100001 mixed_0100001

private theorem check_0100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0100001) (cross:=mixed_0100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0100001) (ps:=profiles) box_0100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt11 pt10 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw63,pw37,pw18,pw64] (by decide +kernel) (gx:=gap3Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private theorem check_010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010000 :=
  adaptiveCornerCheck_split box_010000 true check_0100000 check_0100001

private def box_010001 : RayRectangle := box_01000.half false true

private def pw65 := cornerPower qLo qHi (15752735/33554432:ℚ) (3016532052336,3016532052363) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (24141343/33554432:ℚ) (5934288346891,5934288346915) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (26190305/33554432:ℚ) (6752167984902,6752167984923) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (1024481/33554432:ℚ) (39663582426,39663582430) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw65,pw66,pw67,pw68]⟩

private def gap6Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap7Cap : ℚ := 4*(pw39.cert.values.hi)

private theorem gap7 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_uniform pw39 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw69 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.1)

private def pw70 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_010001 : Fin 3 → ℚ := ![(866819/8388608:ℚ), (1171493/4194304:ℚ), (-3274479/4194304:ℚ)]

private def mixed_010001 : ℚ := (-178501/524288:ℚ)

private def form_010001 : CornerBilinear := cornerBilinearOf 0 shift_010001 mixed_010001

private theorem check_010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010001) (cross:=mixed_010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010001) (ps:=profiles) box_010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt12 pt5 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw14,pw69,pw29,pw70] (by decide +kernel) (gx:=gap6Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private theorem check_01000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01000 :=
  adaptiveCornerCheck_split box_01000 false check_010000 check_010001

private def box_01001 : RayRectangle := box_0100.half true true

private def box_010010 : RayRectangle := box_01001.half false false

private def box_0100100 : RayRectangle := box_010010.half false false

private def box_01001000 : RayRectangle := box_0100100.half true false

private theorem check_01001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01001000 :=
  adaptiveCornerCheck_omitted (r:=box_01001000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(1582545579396,1582545579418),
    (4444444444440,4444444444509),
    (5634096291049,5634096291111)⟩,⟨(1111111111109,1111111111128),
    (2962962962958,2962962963027),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_01001001 : RayRectangle := box_0100100.half true true

private theorem check_01001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01001001 :=
  adaptiveCornerCheck_omitted (r:=box_01001001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100100 :=
  adaptiveCornerCheck_split box_0100100 true check_01001000 check_01001001

private def box_0100101 : RayRectangle := box_010010.half false true

private def pw71 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.1)

private def pw72 := cornerPower qLo qHi (5496593/16777216:ℚ) (1705632501520,1705632501544) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (15982353/16777216:ℚ) (9259558811755,9259558811763) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (15474927/16777216:ℚ) (8797952767413,8797952767423) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (3399441/16777216:ℚ) (796390120686,796390120703) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw71,pw13,![pw72,pw73,pw74,pw75]⟩

private def pw76 := cornerPower qLo qHi (8929631/16777216:ℚ) (3680445180429,3680445180457) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (15221087/16777216:ℚ) (8570317956420,8570317956432) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (16236193/16777216:ℚ) (9493731915479,9493731915485) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (6832479/16777216:ℚ) (2407909772142,2407909772168) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw71,pw3,![pw76,pw77,pw78,pw79]⟩

private def pw80 := cornerPower qLo qHi (19475533/33554432:ℚ) (4222171836886,4222171836913) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (27864141/33554432:ℚ) (7448808647813,7448808647830) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (30856115/33554432:ℚ) (8755756185022,8755756185033) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (11086925/33554432:ℚ) (1728741530745,1728741530768) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw43,pw3,![pw80,pw81,pw82,pw83]⟩

private def gap8Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw17.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap9Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw70.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw70 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw84 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.1)

private def shift_0100101 : Fin 3 → ℚ := ![(4647699/16777216:ℚ), (953951/2097152:ℚ), (-4327517/4194304:ℚ)]

private def mixed_0100101 : ℚ := (-236535/524288:ℚ)

private def form_0100101 : CornerBilinear := cornerBilinearOf 0 shift_0100101 mixed_0100101

private theorem check_0100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0100101) (cross:=mixed_0100101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0100101) (ps:=profiles) box_0100101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt15 pt12 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw30,pw18,pw18,pw84] (by decide +kernel) (gx:=gap8Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_010010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010010 :=
  adaptiveCornerCheck_split box_010010 false check_0100100 check_0100101

private def box_010011 : RayRectangle := box_01001.half false true

private def pw85 := cornerPower qLo qHi (22618083/33554432:ℚ) (5351866576525,5351866576551) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (27713565/33554432:ℚ) (7385110262384,7385110262402) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (5840867/33554432:ℚ) (626010246484,626010246499) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw85,pw85,pw86,pw87]⟩

private def pw88 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.1)

private def pw89 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw90 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_010011 : Fin 3 → ℚ := ![(655677/16777216:ℚ), (144307/1048576:ℚ), (-1098259/2097152:ℚ)]

private def mixed_010011 : ℚ := (237263/1048576:ℚ)

private def form_010011 : CornerBilinear := cornerBilinearOf 0 shift_010011 mixed_010011

private theorem check_010011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010011) (cross:=mixed_010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010011) (ps:=profiles) box_010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt16 pt13 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw89,pw69,pw90] (by decide +kernel) (gx:=gap6Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_01001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01001 :=
  adaptiveCornerCheck_split box_01001 false check_010010 check_010011

private theorem check_0100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100 :=
  adaptiveCornerCheck_split box_0100 true check_01000 check_01001

private def box_0101 : RayRectangle := box_010.half true true

private def box_01010 : RayRectangle := box_0101.half false false

private def box_010100 : RayRectangle := box_01010.half true false

private def box_0101000 : RayRectangle := box_010100.half false false

private def box_01010000 : RayRectangle := box_0101000.half true false

private theorem check_01010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010000 :=
  adaptiveCornerCheck_omitted (r:=box_01010000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(4017478628693,4017478628721),
    (6666666666663,6666666666715),
    (7596218781107,7596218781148)⟩,⟨(3333333333331,3333333333358),
    (5634096291049,5634096291111),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_01010001 : RayRectangle := box_0101000.half true true

private theorem check_01010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010001 :=
  adaptiveCornerCheck_omitted (r:=box_01010001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(5521833861285,5521833861310),
    (7596218781107,7596218781148),
    (8451144436577,8451144436606)⟩,⟨(4747636738191,4747636738218),
    (6666666666663,6666666666715),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0101000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101000 :=
  adaptiveCornerCheck_split box_0101000 true check_01010000 check_01010001

private def box_0101001 : RayRectangle := box_010100.half false true

private def box_01010010 : RayRectangle := box_0101001.half true false

private theorem check_01010010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010010 :=
  adaptiveCornerCheck_omitted (r:=box_01010010) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(4017478628693,4017478628721),
    (6666666666663,6666666666715),
    (7596218781107,7596218781148)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_01010011 : RayRectangle := box_0101001.half true true

private theorem check_01010011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010011 :=
  adaptiveCornerCheck_omitted (r:=box_01010011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(5521833861285,5521833861310),
    (7596218781107,7596218781148),
    (8451144436577,8451144436606)⟩,⟨(3333333333331,3333333333358),
    (5634096291049,5634096291111),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0101001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101001 :=
  adaptiveCornerCheck_split box_0101001 true check_01010010 check_01010011

private theorem check_010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010100 :=
  adaptiveCornerCheck_split box_010100 false check_0101000 check_0101001

private def box_010101 : RayRectangle := box_01010.half true true

private def box_0101010 : RayRectangle := box_010101.half false false

private def box_01010100 : RayRectangle := box_0101010.half false false

private def box_010101000 : RayRectangle := box_01010100.half true false

private theorem check_010101000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010101000 :=
  adaptiveCornerCheck_omitted (r:=box_010101000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(7195706193738,7195706193757),
    (8451144436577,8451144436606),
    (9248618931175,9248618931191)⟩,⟨(6762016379352,6762016379372),
    (8031758343689,8031758343724),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_010101001 : RayRectangle := box_01010100.half true true

private def pw91 := cornerPower qLo qHi (7068637/8388608:ℚ) (7623446354222,7623446354239) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (8117213/8388608:ℚ) (9492094365833,9492094365840) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (8660003/8388608:ℚ) (10517610580874,10517610580881) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw0,pw71,![pw91,pw92,pw93,pw91]⟩

private def pw94 := cornerPower qLo qHi (31867833/33554432:ℚ) (9215120655710,9215120655718) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (35241031/33554432:ℚ) (10808306774160,10808306774169) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw94,pw94,pw95,pw94]⟩

private def pw96 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw97 := cornerPower qLo qHi (14536129/16777216:ℚ) (7967142739004,7967142739019) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (15584705/16777216:ℚ) (8897078543577,8897078543587) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (16921151/16777216:ℚ) (10136317813477,10136317813481) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (13487553/16777216:ℚ) (7075653951584,7075653951604) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw96,pw71,![pw97,pw98,pw99,pw100]⟩

private def pw101 := cornerPower qLo qHi (16338877/16777216:ℚ) (9589072196796,9589072196802) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (15290301/16777216:ℚ) (8632168150222,8632168150234) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (17215555/16777216:ℚ) (10417256903271,10417256903276) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw96,pw0,![pw101,pw102,pw103,pw102]⟩

private def pw104 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.1)

private def gap10Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-15/16:ℚ) pw69.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw69 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap11Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw89.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw89 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw105 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.1)

private def shift_010101001 : Fin 3 → ℚ := ![(2259935/16777216:ℚ), (336343/1048576:ℚ), (-1691509/2097152:ℚ)]

private def mixed_010101001 : ℚ := (-12211/131072:ℚ)

private def form_010101001 : CornerBilinear := cornerBilinearOf 0 shift_010101001 mixed_010101001

private theorem check_010101001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010101001) (cross:=mixed_010101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010101001) (ps:=profiles) box_010101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt19 pt20 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw105,pw18,pw37,pw18] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private theorem check_01010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010100 :=
  adaptiveCornerCheck_split box_01010100 true check_010101000 check_010101001

private def box_01010101 : RayRectangle := box_0101010.half false true

private theorem check_01010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010101 :=
  adaptiveCornerCheck_omitted (r:=box_01010101) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(6762016379352,6762016379372),
    (7596218781107,7596218781148),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101010 :=
  adaptiveCornerCheck_split box_0101010 false check_01010100 check_01010101

private def box_0101011 : RayRectangle := box_010101.half false true

private theorem check_0101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101011 :=
  adaptiveCornerCheck_omitted (r:=box_0101011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (6666666666663,6666666666715),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010101 :=
  adaptiveCornerCheck_split box_010101 false check_0101010 check_0101011

private theorem check_01010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010 :=
  adaptiveCornerCheck_split box_01010 true check_010100 check_010101

private def box_01011 : RayRectangle := box_0101.half false true

private def box_010110 : RayRectangle := box_01011.half true false

private def pw106 := cornerPower qLo qHi (26602419/33554432:ℚ) (6921340148092,6921340148113) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (32117837/33554432:ℚ) (9329964764879,9329964764887) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (18213811/33554432:ℚ) (3796922047309,3796922047337) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw43,pw43,![pw106,pw106,pw107,pw108]⟩

private def pw109 := cornerPower qLo qHi (29946609/33554432:ℚ) (8350246635993,8350246636006) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (21558001/33554432:ℚ) (4959787617758,4959787617785) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (28773647/33554432:ℚ) (7837830360148,7837830360164) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (13169393/33554432:ℚ) (2270980368231,2270980368256) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw3,pw43,![pw109,pw110,pw111,pw112]⟩

private def gap12Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw14.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw113 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw114 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.1)

private def shift_010110 : Fin 3 → ℚ := ![(3337645/16777216:ℚ), (727517/2097152:ℚ), (-1768751/2097152:ℚ)]

private def mixed_010110 : ℚ := (-25205/131072:ℚ)

private def form_010110 : CornerBilinear := cornerBilinearOf 0 shift_010110 mixed_010110

private theorem check_010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010110) (cross:=mixed_010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010110) (ps:=profiles) box_010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt22 pt17 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw113,pw18,pw114] (by decide +kernel) (gx:=gap6Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_010111 : RayRectangle := box_01011.half true true

private def box_0101110 : RayRectangle := box_010111.half false false

private theorem check_0101110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101110 :=
  adaptiveCornerCheck_omitted (r:=box_0101110) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(4017478628693,4017478628721),
    (5634096291049,5634096291111),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0101111 : RayRectangle := box_010111.half false true

private theorem check_0101111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101111 :=
  adaptiveCornerCheck_omitted (r:=box_0101111) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩,⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(2697513854924,2697513854951),
    (4444444444440,4444444444509),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010111 :=
  adaptiveCornerCheck_split box_010111 false check_0101110 check_0101111

private theorem check_01011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01011 :=
  adaptiveCornerCheck_split box_01011 true check_010110 check_010111

private theorem check_0101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101 :=
  adaptiveCornerCheck_split box_0101 false check_01010 check_01011

private theorem check_010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_split box_010 true check_0100 check_0101

private def box_011 : RayRectangle := box_01.half false true

private def box_0110 : RayRectangle := box_011.half true false

private def pw115 := cornerPower qLo qHi (29808143/33554432:ℚ) (8289134749482,8289134749495) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (13030927/33554432:ℚ) (2233251811026,2233251811051) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (20523505/33554432:ℚ) (4587891147599,4587891147626) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (3746289/33554432:ℚ) (309656464497,309656464507) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw19,pw3,![pw115,pw116,pw117,pw118]⟩

private def gap13Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap13 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw119 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.1)

private def shift_0110 : Fin 3 → ℚ := ![(159335/2097152:ℚ), (471007/2097152:ℚ), (-5916999/8388608:ℚ)]

private def mixed_0110 : ℚ := (-85685/524288:ℚ)

private def form_0110 : CornerBilinear := cornerBilinearOf 0 shift_0110 mixed_0110

private theorem check_0110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110) (cross:=mixed_0110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110) (ps:=profiles) box_0110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt17 pt7 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw119,pw113,pw114] (by decide +kernel) (gx:=gap1Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_0111 : RayRectangle := box_011.half true true

private def box_01110 : RayRectangle := box_0111.half false false

private def pw120 := cornerPower qLo qHi (18597983/16777216:ℚ) (11773908422356,11773908422372) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (10209375/16777216:ℚ) (4550831094382,4550831094409) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (14956449/16777216:ℚ) (8335353051212,8335353051225) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw120,pw121,pw122,pw121]⟩

private def pw123 := cornerPower qLo qHi (13049063/16777216:ℚ) (6714540416870,6714540416891) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (8854759/16777216:ℚ) (3631654410626,3631654410653) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (12116761/16777216:ℚ) (5970241972232,5970241972256) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (466151/16777216:ℚ) (34157966958,34157966963) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw123,pw124,pw125,pw126]⟩

private def pw127 := cornerPower qLo qHi (40797219/33554432:ℚ) (13631155626009,13631155626040) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (15631395/33554432:ℚ) (2979787380235,2979787380263) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (26311645/33554432:ℚ) (6801817314548,6801817314568) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw127,pw128,pw129,pw128]⟩

private def gap14Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw70.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw70 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap15Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw130 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.1)

private def pw131 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.1)

private def shift_01110 : Fin 3 → ℚ := ![(1009675/8388608:ℚ), (835471/4194304:ℚ), (-6431695/8388608:ℚ)]

private def mixed_01110 : ℚ := (-60605/1048576:ℚ)

private def form_01110 : CornerBilinear := cornerBilinearOf 0 shift_01110 mixed_01110

private theorem check_01110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01110) (cross:=mixed_01110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01110) (ps:=profiles) box_01110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt25 pt26 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw130,pw88,pw29,pw131] (by decide +kernel) (gx:=gap14Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_01111 : RayRectangle := box_0111.half false true

private def pw132 := cornerPower qLo qHi (44580365/33554432:ℚ) (15688247500677,15688247500727) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (11025933/33554432:ℚ) (1713692416484,1713692416507) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (22528499/33554432:ℚ) (5318308639483,5318308639509) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw19,pw0,![pw132,pw133,pw134,pw133]⟩

private def gap16Cap : ℚ := 4*(pw39.cert.values.hi)

private theorem gap16 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_uniform pw39 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw135 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def pw136 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw137 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def shift_01111 : Fin 3 → ℚ := ![(1741295/16777216:ℚ), (69677/524288:ℚ), (-3191807/4194304:ℚ)]

private def mixed_01111 : ℚ := (-73129/2097152:ℚ)

private def form_01111 : CornerBilinear := cornerBilinearOf 0 shift_01111 mixed_01111

private theorem check_01111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01111) (cross:=mixed_01111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01111) (ps:=profiles) box_01111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt27 pt24 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw135,pw136,pw137,pw36] (by decide +kernel) (gx:=gap16Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_0111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_split box_0111 false check_01110 check_01111

private theorem check_011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 true check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 false check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 true check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def pw138 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw139 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pt29 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw138,pw138,pw138,pw139]⟩

private def pw140 := cornerPower qLo qHi (63803453/33554432:ℚ) (27691978526091,27691978526284) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (3305411/33554432:ℚ) (253919779684,253919779694) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw140,pw141,pw141,pw141]⟩

private def gap17Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap17 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap18Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap18 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw142 := cornerPower (2-qHi) (2-qLo) (32/61:ℚ) (7650940999994,7650941000050) (HlawkaLower.criticalCornerPowers.2.2.2.2.2.1.2.2.2.2.2.1)

private def pw143 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.1)

private def pw144 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_1 : Fin 3 → ℚ := ![(-418943/16777216:ℚ), (1029323/8388608:ℚ), (-5303495/8388608:ℚ)]

private def mixed_1 : ℚ := (-2252259/8388608:ℚ)

private def form_1 : CornerBilinear := cornerBilinearOf 0 shift_1 mixed_1

private theorem check_1 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1) (cross:=mixed_1)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1) (ps:=profiles) box_1 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt28 pt29 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw142,pw143,pw88,pw144] (by decide +kernel) (gx:=gap17Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private theorem check_root : AdaptiveCornerCheck 0 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 6 → Fin 4 → ℚ := ![![(397/2640:ℚ), (2987/7920:ℚ), (1871/3960:ℚ), (0:ℚ)], ![(1191/8000:ℚ), (2987/8000:ℚ), (1871/4000:ℚ), (1/100:ℚ)], ![(2179/15840:ℚ), (2059/5280:ℚ), (1871/3960:ℚ), (0:ℚ)], ![(2179/16000:ℚ), (6177/16000:ℚ), (1871/4000:ℚ), (1/100:ℚ)], ![(2179/15840:ℚ), (2987/7920:ℚ), (7687/15840:ℚ), (0:ℚ)], ![(2179/16000:ℚ), (2987/8000:ℚ), (7687/16000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(1871/3960:ℚ), (2987/7920:ℚ), (397/2640:ℚ)], ![(1940317701/4194304000:ℚ), (1592384681/4194304000:ℚ), (330800809/2097152000:ℚ)], ![(1871/3960:ℚ), (2059/5280:ℚ), (2179/15840:ℚ)], ![(3884035197/8388608000:ℚ), (821607689/2097152000:ℚ), (1218142047/8388608000:ℚ)], ![(7687/15840:ℚ), (2987/7920:ℚ), (2179/15840:ℚ)], ![(124621213/262144000:ℚ), (397820329/1048576000:ℚ), (152270819/1048576000:ℚ)]]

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


end HlawkaExplicitHighZeroBox1100111Ray0
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    (let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(247/1980:ℚ), (1063/2640:ℚ), (3743/7920:ℚ), (0:ℚ)], ![(247/2000:ℚ), (3189/8000:ℚ), (3743/8000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (17/40:ℚ), (3743/7920:ℚ), (0:ℚ)], ![(811/8000:ℚ), (1683/4000:ℚ), (3743/8000:ℚ), (1/100:ℚ)], ![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(3743/7920:ℚ), (1063/2640:ℚ), (247/1980:ℚ)], ![(972356107/2097152000:ℚ), (1692397807/4194304000:ℚ), (557193979/4194304000:ℚ)], ![(3743/7920:ℚ), (17/40:ℚ), (811/7920:ℚ)], ![(3888204883/8388608000:ℚ), (1785534403/4194304000:ℚ), (929334311/8388608000:ℚ)], ![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)], ![(3980731979/8388608000:ℚ), (3385984359/8388608000:ℚ), (510945831/4194304000:ℚ)], ![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)], ![(3980644919/8388608000:ℚ), (347862877/838860800:ℚ), (929334311/8388608000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) ∧
    (let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 6 → Fin 4 → ℚ := ![![(17/90:ℚ), (13/36:ℚ), (9/20:ℚ), (0:ℚ)], ![(187/1000:ℚ), (143/400:ℚ), (891/2000:ℚ), (1/100:ℚ)], ![(69/440:ℚ), (173/440:ℚ), (9/20:ℚ), (0:ℚ)], ![(621/4000:ℚ), (1557/4000:ℚ), (891/2000:ℚ), (1/100:ℚ)], ![(69/440:ℚ), (13/36:ℚ), (1909/3960:ℚ), (0:ℚ)], ![(621/4000:ℚ), (143/400:ℚ), (1909/4000:ℚ), (1/100:ℚ)]]
      let A : Fin 6 → Fin 3 → ℚ := ![![(9/20:ℚ), (13/36:ℚ), (17/90:ℚ)], ![(28891003/65536000:ℚ), (609604679/1677721600:ℚ), (1642536221/8388608000:ℚ)], ![(9/20:ℚ), (173/440:ℚ), (69/440:ℚ)], ![(115563997/262144000:ℚ), (1657181087/4194304000:ℚ), (688098961/4194304000:ℚ)], ![(1909/3960:ℚ), (13/36:ℚ), (69/440:ℚ)], ![(3963534373/8388608000:ℚ), (304887571/838860800:ℚ), (1376197917/8388608000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 6,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) ∧
    (let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 6 → Fin 4 → ℚ := ![![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)], ![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)]]
      let A : Fin 6 → Fin 3 → ℚ := ![![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)], ![(3975432039/8388608000:ℚ), (106009687/262144000:ℚ), (1020865977/8388608000:ℚ)], ![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)], ![(3974543759/8388608000:ℚ), (348585287/838860800:ℚ), (928211371/8388608000:ℚ)], ![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)], ![(406717747/838860800:ℚ), (3393192299/8388608000:ℚ), (928238231/8388608000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 6,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) ∧
    (let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 10 → Fin 4 → ℚ := ![![(2179/15840:ℚ), (2059/5280:ℚ), (1871/3960:ℚ), (0:ℚ)], ![(2179/16000:ℚ), (6177/16000:ℚ), (1871/4000:ℚ), (1/100:ℚ)], ![(133/990:ℚ), (173/440:ℚ), (1871/3960:ℚ), (0:ℚ)], ![(133/1000:ℚ), (1557/4000:ℚ), (1871/4000:ℚ), (1/100:ℚ)], ![(247/1980:ℚ), (173/440:ℚ), (1909/3960:ℚ), (0:ℚ)], ![(247/2000:ℚ), (1557/4000:ℚ), (1909/4000:ℚ), (1/100:ℚ)], ![(2179/15840:ℚ), (5999/15840:ℚ), (1277/2640:ℚ), (0:ℚ)], ![(2179/16000:ℚ), (5999/16000:ℚ), (3831/8000:ℚ), (1/100:ℚ)], ![(247/1980:ℚ), (3101/7920:ℚ), (1277/2640:ℚ), (0:ℚ)], ![(247/2000:ℚ), (3101/8000:ℚ), (3831/8000:ℚ), (1/100:ℚ)]]
      let A : Fin 10 → Fin 3 → ℚ := ![![(1871/3960:ℚ), (2059/5280:ℚ), (2179/15840:ℚ)], ![(1937395441/4194304000:ℚ), (3295396141/8388608000:ℚ), (1218420977/8388608000:ℚ)], ![(1871/3960:ℚ), (173/440:ℚ), (133/990:ℚ)], ![(3876110747/8388608000:ℚ), (3320356039/8388608000:ℚ), (596070607/4194304000:ℚ)], ![(1909/3960:ℚ), (173/440:ℚ), (247/1980:ℚ)], ![(1980851259/4194304000:ℚ), (414196993/1048576000:ℚ), (556664769/4194304000:ℚ)], ![(1277/2640:ℚ), (5999/15840:ℚ), (2179/15840:ℚ)], ![(992209529/2097152000:ℚ), (1600554811/4194304000:ℚ), (609330131/4194304000:ℚ)], ![(1277/2640:ℚ), (3101/7920:ℚ), (247/1980:ℚ)], ![(994005829/2097152000:ℚ), (3299242381/8388608000:ℚ), (1113342303/8388608000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 10,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) ∧
    (let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 6 → Fin 4 → ℚ := ![![(397/2640:ℚ), (2987/7920:ℚ), (1871/3960:ℚ), (0:ℚ)], ![(1191/8000:ℚ), (2987/8000:ℚ), (1871/4000:ℚ), (1/100:ℚ)], ![(2179/15840:ℚ), (2059/5280:ℚ), (1871/3960:ℚ), (0:ℚ)], ![(2179/16000:ℚ), (6177/16000:ℚ), (1871/4000:ℚ), (1/100:ℚ)], ![(2179/15840:ℚ), (2987/7920:ℚ), (7687/15840:ℚ), (0:ℚ)], ![(2179/16000:ℚ), (2987/8000:ℚ), (7687/16000:ℚ), (1/100:ℚ)]]
      let A : Fin 6 → Fin 3 → ℚ := ![![(1871/3960:ℚ), (2987/7920:ℚ), (397/2640:ℚ)], ![(1940317701/4194304000:ℚ), (1592384681/4194304000:ℚ), (330800809/2097152000:ℚ)], ![(1871/3960:ℚ), (2059/5280:ℚ), (2179/15840:ℚ)], ![(3884035197/8388608000:ℚ), (821607689/2097152000:ℚ), (1218142047/8388608000:ℚ)], ![(7687/15840:ℚ), (2987/7920:ℚ), (2179/15840:ℚ)], ![(124621213/262144000:ℚ), (397820329/1048576000:ℚ), (152270819/1048576000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 6,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) := by
  intro x y hx hy
  refine ⟨?_,?_,?_,?_,?_⟩
  · obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox1001110Ray0.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj
  · obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox1101Ray0.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj
  · obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox1001111Ray0.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj
  · obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox11001100Ray0.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj
  · obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox1100111Ray0.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj

#print axioms solution

