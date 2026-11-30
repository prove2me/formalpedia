-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p11
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:38:24.252997+00:00
-- url     : https://prove2.me/submissions/a6dddc3a-4a18-4a33-a791-9db0d02e71ca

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

namespace HlawkaExplicitHighZeroBox1011Ray1

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(247/1980:ℚ), (421/990:ℚ), (9/20:ℚ), (0:ℚ)],![(9/20:ℚ), (421/990:ℚ), (247/1980:ℚ)]⟩,
  ⟨![(247/2000:ℚ), (421/1000:ℚ), (891/2000:ℚ), (1/100:ℚ)],![(3719587329/8388608000:ℚ), (1777070519/4194304000:ℚ), (1114879633/8388608000:ℚ)]⟩,
  ⟨![(1/10:ℚ), (9/20:ℚ), (9/20:ℚ), (0:ℚ)],![(9/20:ℚ), (9/20:ℚ), (1/10:ℚ)]⟩,
  ⟨![(99/1000:ℚ), (891/2000:ℚ), (891/2000:ℚ), (1/100:ℚ)],![(1859797497/4194304000:ℚ), (3759655069/8388608000:ℚ), (909357937/8388608000:ℚ)]⟩,
  ⟨![(247/1980:ℚ), (17/40:ℚ), (1783/3960:ℚ), (0:ℚ)],![(1783/3960:ℚ), (17/40:ℚ), (247/1980:ℚ)]⟩,
  ⟨![(247/2000:ℚ), (1683/4000:ℚ), (1783/4000:ℚ), (1/100:ℚ)],![(465210407/1048576000:ℚ), (3552044981/8388608000:ℚ), (1114879763/8388608000:ℚ)]⟩,
  ⟨![(367/3960:ℚ), (3593/7920:ℚ), (3593/7920:ℚ), (0:ℚ)],![(3593/7920:ℚ), (3593/7920:ℚ), (367/3960:ℚ)]⟩,
  ⟨![(367/4000:ℚ), (3593/8000:ℚ), (3593/8000:ℚ), (1/100:ℚ)],![(1874924979/4194304000:ℚ), (3790215093/8388608000:ℚ), (848542949/8388608000:ℚ)]⟩,
  ⟨![(367/3960:ℚ), (17/40:ℚ), (191/396:ℚ), (0:ℚ)],![(191/396:ℚ), (17/40:ℚ), (367/3960:ℚ)]⟩,
  ⟨![(367/4000:ℚ), (1683/4000:ℚ), (191/400:ℚ), (1/100:ℚ)],![(398027719/838860800:ℚ), (3559694561/8388608000:ℚ), (848636249/8388608000:ℚ)]⟩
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

private def pw1 := cornerPower qLo qHi (31528117/33554432:ℚ) (9059908662598,9059908662607) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (35580747/33554432:ℚ) (10973908622337,10973908622347) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw2,pw1]⟩

private def pw3 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw4 := cornerPower qLo qHi (23976133/33554432:ℚ) (5870050412405,5870050412429) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (32364741/33554432:ℚ) (9443899247259,9443899247266) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (34744123/33554432:ℚ) (10567756558853,10567756558860) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.1)

private def pw8 := cornerPower qLo qHi (14778805/16777216:ℚ) (8178983852726,8178983852740) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (16678475/16777216:ℚ) (9906878968571,9906878968574) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (16875957/16777216:ℚ) (10093442177786,10093442177790) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (11004339/16777216:ℚ) (5125127937262,5125127937288) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (15198643/16777216:ℚ) (8550297077488,8550297077500) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (16258637/16777216:ℚ) (9514540739180,9514540739186) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (13101491/16777216:ℚ) (6757348818449,6757348818470) (by decide +kernel)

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

private def pw20 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.1)

private def pw21 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.1)

private def shift_0000000 : Fin 3 → ℚ := ![(138853/2097152:ℚ), (2431005/16777216:ℚ), (-208329/262144:ℚ)]

private def mixed_0000000 : ℚ := (763/131072:ℚ)

private def form_0000000 : CornerBilinear := cornerBilinearOf 1 shift_0000000 mixed_0000000

private theorem check_0000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000000) (cross:=mixed_0000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000000) (ps:=profiles) box_0000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw19,pw19,pw20,pw21] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_0000001 : RayRectangle := box_000000.half true true

private def pw22 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (HlawkaLower.criticalCornerPowers.1.1)

private def pw23 := cornerPower qLo qHi (8264525/16777216:ℚ) (3255523719704,3255523719732) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (16653133/16777216:ℚ) (9883031224114,9883031224118) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (16901299/16777216:ℚ) (10117475921829,10117475921833) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw22,![pw23,pw24,pw25,pw23]⟩

private def pw26 := cornerPower qLo qHi (7287603/16777216:ℚ) (2667038614808,2667038614834) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (15676211/16777216:ℚ) (8980018151328,8980018151338) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (15781069/16777216:ℚ) (9075408561903,9075408561912) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (9384755/16777216:ℚ) (3982160725321,3982160725349) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw7,pw22,![pw26,pw27,pw28,pw29]⟩

private def pw30 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.1)

private def gap2Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw30.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw30 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw31 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.1)

private def pw32 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.1)

private def pw33 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.1)

private def shift_0000001 : Fin 3 → ℚ := ![(85265/1048576:ℚ), (749781/4194304:ℚ), (-3143891/4194304:ℚ)]

private def mixed_0000001 : ℚ := (13611/524288:ℚ)

private def form_0000001 : CornerBilinear := cornerBilinearOf 1 shift_0000001 mixed_0000001

private theorem check_0000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000001) (cross:=mixed_0000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000001) (ps:=profiles) box_0000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt3 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw31,pw32,pw20,pw33] (by decide +kernel) (gx:=gap0Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private theorem check_000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000 :=
  adaptiveCornerCheck_split box_000000 true check_0000000 check_0000001

private def box_000001 : RayRectangle := box_00000.half false true

private def pw34 := cornerPower qLo qHi (27142017/33554432:ℚ) (7145171102009,7145171102028) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (31578239/33554432:ℚ) (9082747553700,9082747553709) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (35530625/33554432:ℚ) (10949417163500,10949417163510) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw34,pw34,pw35,pw36]⟩

private def pw37 := cornerPower qLo qHi (12586783/33554432:ℚ) (2113816389951,2113816389976) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (29363999/33554432:ℚ) (8094232729473,8094232729487) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (29356257/33554432:ℚ) (8090850530508,8090850530523) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (20975391/33554432:ℚ) (4749025773165,4749025773192) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw3,pw22,![pw37,pw38,pw39,pw40]⟩

private def gap3Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw18.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw41 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (HlawkaLower.criticalCornerPowers.1.2.2.2.1)

private def gap4Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw30.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw30 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw42 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw43 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.1)

private def shift_000001 : Fin 3 → ℚ := ![(535899/2097152:ℚ), (5441247/16777216:ℚ), (-1801803/4194304:ℚ)]

private def mixed_000001 : ℚ := (213585/524288:ℚ)

private def form_000001 : CornerBilinear := cornerBilinearOf 1 shift_000001 mixed_000001

private theorem check_000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000001) (cross:=mixed_000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000001) (ps:=profiles) box_000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt5 pt6 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw42,pw43,pw32,pw20] (by decide +kernel) (gx:=gap3Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private theorem check_00000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000 :=
  adaptiveCornerCheck_split box_00000 false check_000000 check_000001

private def box_00001 : RayRectangle := box_0000.half false true

private def pw44 := cornerPower qLo qHi (2884861/4194304:ℚ) (5525710156656,5525710156681) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (3406595/4194304:ℚ) (7191433001471,7191433001490) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (4982013/4194304:ℚ) (13136145366822,13136145366849) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw22,pw0,![pw44,pw44,pw45,pw46]⟩

private def pw47 := cornerPower qLo qHi (8327287/33554432:ℚ) (1098265187633,1098265187652) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (25104503/33554432:ℚ) (6313896768915,6313896768938) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (25227145/33554432:ℚ) (6362854777484,6362854777507) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw22,pw22,![pw47,pw48,pw49,pw48]⟩

private def pw50 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw51 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.1)

private def shift_00001 : Fin 3 → ℚ := ![(-261559/4194304:ℚ), (180147/2097152:ℚ), (-6755727/8388608:ℚ)]

private def mixed_00001 : ℚ := (-196367/2097152:ℚ)

private def form_00001 : CornerBilinear := cornerBilinearOf 1 shift_00001 mixed_00001

private theorem check_00001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00001) (cross:=mixed_00001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00001) (ps:=profiles) box_00001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt7 pt8 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw50,pw42,pw19,pw51] (by decide +kernel) (gx:=gap2Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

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

private def pw52 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (125315/262144:ℚ) (3104281460822,3104281460849) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (256387/262144:ℚ) (9654165651714,9654165651719) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (259709/262144:ℚ) (9853176688711,9853176688715) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (133507/262144:ℚ) (3432014477089,3432014477116) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw52,pw22,![pw53,pw54,pw55,pw56]⟩

private def pw57 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.1)

private def pw58 := cornerPower qLo qHi (12377789/33554432:ℚ) (2058457653400,2058457653424) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (33349309/33554432:ℚ) (9903282381193,9903282381197) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (32710979/33554432:ℚ) (9604529633735,9604529633741) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (13426365/33554432:ℚ) (2341614944033,2341614944059) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw52,pw57,![pw58,pw59,pw60,pw61]⟩

private def pw62 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw63 := cornerPower qLo qHi (15551761/33554432:ℚ) (2955762733883,2955762733910) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (32328977/33554432:ℚ) (9427364259467,9427364259473) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (32682735/33554432:ℚ) (9591388947393,9591388947399) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (17648913/33554432:ℚ) (3611975996234,3611975996261) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw62,pw22,![pw63,pw64,pw65,pw66]⟩

private def pw67 := cornerPower qLo qHi (11892913/33554432:ℚ) (1932124810002,1932124810026) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (32864433/33554432:ℚ) (9676040964642,9676040964647) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (32147279/33554432:ℚ) (9343524038470,9343524038477) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (13990065/33554432:ℚ) (2499337725752,2499337725778) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw62,pw57,![pw67,pw68,pw69,pw70]⟩

private def pw71 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.1)

private def gap5Cap : ℚ := cornerBlendUpper qHi (-31/32:ℚ) (-15/16:ℚ) pw43.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-31/32:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw72 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap6Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-3/8:ℚ) pw72.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw72 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw73 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0001000001 : Fin 3 → ℚ := ![(50461/524288:ℚ), (3478775/16777216:ℚ), (-725603/1048576:ℚ)]

private def mixed_0001000001 : ℚ := (3683/65536:ℚ)

private def form_0001000001 : CornerBilinear := cornerBilinearOf 1 shift_0001000001 mixed_0001000001

private theorem check_0001000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001000001) (cross:=mixed_0001000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001000001) (ps:=profiles) box_0001000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt11 pt12 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw30,pw32,pw32,pw73] (by decide +kernel) (gx:=gap5Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_000100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100000 :=
  adaptiveCornerCheck_split box_000100000 false check_0001000000 check_0001000001

private def box_000100001 : RayRectangle := box_00010000.half true true

private def box_0001000010 : RayRectangle := box_000100001.half false false

private theorem check_0001000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000010 :=
  adaptiveCornerCheck_omitted (r:=box_0001000010) (main:=1) ![⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1582545579396,1582545579418),
    (5634096291049,5634096291111),
    (4444444444440,4444444444509)⟩,⟨(1709780940572,1709780940595),
    (5904169184603,5904169184663),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001000011 : RayRectangle := box_000100001.half false true

private def box_00010000110 : RayRectangle := box_0001000011.half true false

private theorem check_00010000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000110 :=
  adaptiveCornerCheck_omitted (r:=box_00010000110) (main:=1) ![⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1840611287094,1840611287117),
    (5634096291049,5634096291111),
    (5064145854069,5064145854135)⟩,⟨(2254005459782,2254005459808),
    (6165745954114,6165745954171),
    (5354505562457,5354505562521)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010000111 : RayRectangle := box_0001000011.half true true

private theorem check_00010000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000111 :=
  adaptiveCornerCheck_omitted (r:=box_00010000111) (main:=1) ![⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1339159542896,1339159542917),
    (5064145854069,5064145854135),
    (4444444444440,4444444444509)⟩,⟨(1709780940572,1709780940595),
    (5634096291049,5634096291111),
    (4761456152524,4761456152591)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000011 :=
  adaptiveCornerCheck_split box_0001000011 true check_00010000110 check_00010000111

private theorem check_000100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100001 :=
  adaptiveCornerCheck_split box_000100001 false check_0001000010 check_0001000011

private theorem check_00010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000 :=
  adaptiveCornerCheck_split box_00010000 true check_000100000 check_000100001

private def box_00010001 : RayRectangle := box_0001000.half false true

private def box_000100010 : RayRectangle := box_00010001.half true false

private def pw74 := cornerPower qLo qHi (10924395/33554432:ℚ) (1688746912198,1688746912221) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (31895915/33554432:ℚ) (9227994475475,9227994475483) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (31018645/33554432:ℚ) (8828966624849,8828966624859) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (15118699/33554432:ℚ) (2826374864667,2826374864694) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw7,pw57,![pw74,pw75,pw76,pw77]⟩

private def pw78 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.1)

private def gap7Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-7/8:ℚ) pw16.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw79 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.1)

private def pw80 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.1)

private def shift_000100010 : Fin 3 → ℚ := ![(104169/1048576:ℚ), (440935/2097152:ℚ), (-1441141/2097152:ℚ)]

private def mixed_000100010 : ℚ := (8037/131072:ℚ)

private def form_000100010 : CornerBilinear := cornerBilinearOf 1 shift_000100010 mixed_000100010

private theorem check_000100010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100010) (cross:=mixed_000100010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100010) (ps:=profiles) box_000100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt13 pt5 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw79,pw32,pw32,pw80] (by decide +kernel) (gx:=gap7Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_000100011 : RayRectangle := box_00010001.half true true

private def box_0001000110 : RayRectangle := box_000100011.half false false

private def box_00010001100 : RayRectangle := box_0001000110.half true false

private def pw81 := cornerPower qLo qHi (5/16:ℚ) (1582545579396,1582545579418) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw82 := cornerPower qLo qHi (10085397/33554432:ℚ) (1487850862283,1487850862305) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (33154069/33554432:ℚ) (9811547346662,9811547346666) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (31857643/33554432:ℚ) (9210450825950,9210450825958) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (12182549/33554432:ℚ) (2007233591577,2007233591601) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw62,pw81,![pw82,pw83,pw84,pw85]⟩

private def pw86 := cornerPower qLo qHi (29/32:ℚ) (8555388077909,8555388077921) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (11408437/33554432:ℚ) (1808870334735,1808870334759) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (32379957/33554432:ℚ) (9450937395519,9450937395526) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (31583179/33554432:ℚ) (9084999692469,9084999692478) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (14554165/33554432:ℚ) (2660938801794,2660938801821) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw86,pw57,![pw87,pw88,pw89,pw90]⟩

private def pw91 := cornerPower qLo qHi (2400977/8388608:ℚ) (1376850736272,1376850736294) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (8168145/8388608:ℚ) (9586665897232,9586665897238) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (7822639/8388608:ℚ) (8951949188919,8951949188929) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (3187409/8388608:ℚ) (2157327957324,2157327957349) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw86,pw81,![pw91,pw92,pw93,pw94]⟩

private def gap8Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-29/32:ℚ) pw42.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-29/32:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw42 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw95 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (HlawkaLower.criticalCornerPowers.2.1.2.2.1)

private def gap9Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-5/16:ℚ) pw95.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-5/16:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw95 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw96 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.1)

private def shift_00010001100 : Fin 3 → ℚ := ![(28867/262144:ℚ), (3828413/16777216:ℚ), (-334665/524288:ℚ)]

private def mixed_00010001100 : ℚ := (2987/32768:ℚ)

private def form_00010001100 : CornerBilinear := cornerBilinearOf 1 shift_00010001100 mixed_00010001100

private theorem check_00010001100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010001100) (cross:=mixed_00010001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010001100) (ps:=profiles) box_00010001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt15 pt16 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw72,pw32,pw19,pw96] (by decide +kernel) (gx:=gap8Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_00010001101 : RayRectangle := box_0001000110.half true true

private def pw97 := cornerPower qLo qHi (8296873/33554432:ℚ) (1091914338366,1091914338386) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (33462697/33554432:ℚ) (9956703117748,9956703117751) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (31549015/33554432:ℚ) (9069428590995,9069428591004) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (10394025/33554432:ℚ) (1560658070821,1560658070844) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw62,pw41,![pw97,pw98,pw99,pw100]⟩

private def pw101 := cornerPower qLo qHi (244359/1048576:ℚ) (994026073173,994026073192) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (1030791/1048576:ℚ) (9732509707682,9732509707686) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (968057/1048576:ℚ) (8810557952966,8810557952976) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (342663/1048576:ℚ) (1698759444838,1698759444861) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw86,pw41,![pw101,pw102,pw103,pw104]⟩

private def pw105 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap10Cap : ℚ := cornerBlendUpper qHi (-5/16:ℚ) (-1/4:ℚ) pw105.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-5/16:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw105 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw106 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def shift_00010001101 : Fin 3 → ℚ := ![(63319/524288:ℚ), (4090923/16777216:ℚ), (-154207/262144:ℚ)]

private def mixed_00010001101 : ℚ := (513/4096:ℚ)

private def form_00010001101 : CornerBilinear := cornerBilinearOf 1 shift_00010001101 mixed_00010001101

private theorem check_00010001101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010001101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010001101) (cross:=mixed_00010001101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010001101) (ps:=profiles) box_00010001101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt18 pt17 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw32,pw19,pw106] (by decide +kernel) (gx:=gap8Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_0001000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000110 :=
  adaptiveCornerCheck_split box_0001000110 true check_00010001100 check_00010001101

private def box_0001000111 : RayRectangle := box_000100011.half false true

private def pw107 := cornerPower qLo qHi (7343099/33554432:ℚ) (899766851545,899766851562) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (32508923/33554432:ℚ) (9510668175655,9510668175661) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (30405637/33554432:ℚ) (8554020469512,8554020469524) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (11537403/33554432:ℚ) (1841387062528,1841387062552) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw7,pw41,![pw107,pw108,pw109,pw110]⟩

private def gap11Cap : ℚ := cornerBlendUpper qHi (-29/32:ℚ) (-7/8:ℚ) pw16.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-29/32:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap12Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-1/4:ℚ) pw105.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw105 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw111 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0001000111 : Fin 3 → ℚ := ![(63205/524288:ℚ), (4047399/16777216:ℚ), (-317465/524288:ℚ)]

private def mixed_0001000111 : ℚ := (7653/65536:ℚ)

private def form_0001000111 : CornerBilinear := cornerBilinearOf 1 shift_0001000111 mixed_0001000111

private theorem check_0001000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001000111) (cross:=mixed_0001000111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001000111) (ps:=profiles) box_0001000111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt19 pt14 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw111,pw32,pw19,pw79] (by decide +kernel) (gx:=gap11Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private theorem check_000100011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100011 :=
  adaptiveCornerCheck_split box_000100011 false check_0001000110 check_0001000111

private theorem check_00010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010001 :=
  adaptiveCornerCheck_split box_00010001 true check_000100010 check_000100011

private theorem check_0001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000 :=
  adaptiveCornerCheck_split box_0001000 false check_00010000 check_00010001

private def box_0001001 : RayRectangle := box_000100.half false true

private def pw112 := cornerPower qLo qHi (681255/4194304:ℚ) (560931113730,560931113744) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (3826983/4194304:ℚ) (8647949575152,8647949575164) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (3513049/4194304:ℚ) (7550859796555,7550859796572) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (1729831/4194304:ℚ) (2456599174663,2456599174689) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw3,pw41,![pw112,pw113,pw114,pw115]⟩

private def gap13Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw105.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw105 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw116 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (HlawkaLower.criticalCornerPowers.2.2.1.1)

private def shift_0001001 : Fin 3 → ℚ := ![(299457/2097152:ℚ), (4304343/16777216:ℚ), (-2370255/4194304:ℚ)]

private def mixed_0001001 : ℚ := (23841/131072:ℚ)

private def form_0001001 : CornerBilinear := cornerBilinearOf 1 shift_0001001 mixed_0001001

private theorem check_0001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001001) (cross:=mixed_0001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001001) (ps:=profiles) box_0001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt20 pt7 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw32,pw19,pw116] (by decide +kernel) (gx:=gap3Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private theorem check_000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100 :=
  adaptiveCornerCheck_split box_000100 false check_0001000 check_0001001

private def box_000101 : RayRectangle := box_00010.half true true

private def box_0001010 : RayRectangle := box_000101.half true false

private def box_00010100 : RayRectangle := box_0001010.half false false

private def box_000101000 : RayRectangle := box_00010100.half false false

private theorem check_000101000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101000 :=
  adaptiveCornerCheck_omitted (r:=box_000101000) (main:=1) ![⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩,⟨(899171284973,899171284991),
    (5064145854069,5064145854135),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000101001 : RayRectangle := box_00010100.half false true

private def box_0001010010 : RayRectangle := box_000101001.half true false

private def box_00010100100 : RayRectangle := box_0001010010.half false false

private theorem check_00010100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010100100 :=
  adaptiveCornerCheck_omitted (r:=box_00010100100) (main:=1) ![⟨(8790356821163,8790356821174),
    (9629511313651,9629511313660),
    (9440428223900,9440428223913)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(899171284973,899171284991),
    (4444444444440,4444444444509),
    (3756064194031,3756064194101)⟩,⟨(1458978784957,1458978784979),
    (5354505562457,5354505562521),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010100101 : RayRectangle := box_0001010010.half false true

private def pw117 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw118 := cornerPower qLo qHi (6061041/33554432:ℚ) (663821994656,663821994671) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (33324017/33554432:ℚ) (9891380978970,9891380978974) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (30639119/33554432:ℚ) (8658363116037,8658363116048) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (9206769/33554432:ℚ) (1287708223243,1287708223264) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw86,pw117,![pw118,pw119,pw120,pw121]⟩

private def pw122 := cornerPower qLo qHi (5591109/33554432:ℚ) (584117033239,584117033254) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (32854085/33554432:ℚ) (9671212523223,9671212523228) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (30060475/33554432:ℚ) (8400625360151,8400625360164) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (9785413/33554432:ℚ) (1418320757800,1418320757822) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw7,pw117,![pw122,pw123,pw124,pw125]⟩

private def pw126 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (HlawkaLower.criticalCornerPowers.2.1.1)

private def gap14Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-3/16:ℚ) pw126.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-3/16:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw126 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00010100101 : Fin 3 → ℚ := ![(73727/524288:ℚ), (4496647/16777216:ℚ), (-261309/524288:ℚ)]

private def mixed_00010100101 : ℚ := (6457/32768:ℚ)

private def form_00010100101 : CornerBilinear := cornerBilinearOf 1 shift_00010100101 mixed_00010100101

private theorem check_00010100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010100101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010100101) (cross:=mixed_00010100101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010100101) (ps:=profiles) box_00010100101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt22 pt20 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw105,pw32,pw43,pw72] (by decide +kernel) (gx:=gap11Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_0001010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010010 :=
  adaptiveCornerCheck_split box_0001010010 false check_00010100100 check_00010100101

private def box_0001010011 : RayRectangle := box_000101001.half true true

private theorem check_0001010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010011 :=
  adaptiveCornerCheck_omitted (r:=box_0001010011) (main:=1) ![⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(527515193131,527515193144),
    (3756064194031,3756064194101),
    (2962962962958,2962962963027)⟩,⟨(1111111111109,1111111111128),
    (5064145854069,5064145854135),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000101001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101001 :=
  adaptiveCornerCheck_split box_000101001 true check_0001010010 check_0001010011

private theorem check_00010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010100 :=
  adaptiveCornerCheck_split box_00010100 false check_000101000 check_000101001

private def box_00010101 : RayRectangle := box_0001010.half false true

private def pw127 := cornerPower qLo qHi (1939165/16777216:ℚ) (327132359891,327132359901) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (16619229/16777216:ℚ) (9851159512098,9851159512102) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (14838051/16777216:ℚ) (8231012998276,8231012998290) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (4036317/16777216:ℚ) (1045511502849,1045511502868) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw7,pw17,![pw127,pw128,pw129,pw130]⟩

private def pw131 := cornerPower qLo qHi (519685/8388608:ℚ) (121743278589,121743278596) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (7859717/8388608:ℚ) (9019293492859,9019293492869) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (6820347/8388608:ℚ) (7203410009486,7203410009505) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (2616837/8388608:ℚ) (1578143548161,1578143548184) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw3,pw17,![pw131,pw132,pw133,pw134]⟩

private def pw135 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap15Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw135.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw135 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00010101 : Fin 3 → ℚ := ![(391031/2097152:ℚ), (2623965/8388608:ℚ), (-356667/1048576:ℚ)]

private def mixed_00010101 : ℚ := (93469/262144:ℚ)

private def form_00010101 : CornerBilinear := cornerBilinearOf 1 shift_00010101 mixed_00010101

private theorem check_00010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010101) (cross:=mixed_00010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010101) (ps:=profiles) box_00010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt24 pt21 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw105,pw32,pw42,pw96] (by decide +kernel) (gx:=gap3Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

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

private def box_000101110 : RayRectangle := box_00010111.half true false

private def box_0001011100 : RayRectangle := box_000101110.half false false

private def box_00010111000 : RayRectangle := box_0001011100.half false false

private theorem check_00010111000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010111000 :=
  adaptiveCornerCheck_omitted (r:=box_00010111000) (main:=1) ![⟨(7864698390614,7864698390629),
    (9248618931175,9248618931191),
    (9053944576526,9053944576545)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (2962962962958,2962962963027),
    (1975308641971,1975308642033)⟩,⟨(1003074095170,1003074095188),
    (4761456152524,4761456152591),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010111001 : RayRectangle := box_0001011100.half false true

private def pw136 := cornerPower qLo qHi (27/32:ℚ) (7639265736443,7639265736460) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (3421703/33554432:ℚ) (268224018564,268224018574) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (32781831/33554432:ℚ) (9637523151812,9637523151817) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (29084153/33554432:ℚ) (7972309986192,7972309986208) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (8664583/33554432:ℚ) (1169603131857,1169603131877) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw136,pw17,![pw137,pw138,pw139,pw140]⟩

private def pw141 := cornerPower qLo qHi (448085/8388608:ℚ) (96251047072,96251047078) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (8312405/8388608:ℚ) (9856403360713,9856403360717) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (7154091/8388608:ℚ) (7770034011230,7770034011246) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (1758805/8388608:ℚ) (840711506418,840711506435) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw136,pw15,![pw141,pw142,pw143,pw144]⟩

private def pw145 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw146 := cornerPower qLo qHi (1484473/16777216:ℚ) (214190673962,214190673971) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (16164537/16777216:ℚ) (9427409091603,9427409091610) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (14244167/16777216:ℚ) (7715007728167,7715007728183) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (4630201/16777216:ℚ) (1299617901759,1299617901780) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw145,pw17,![pw146,pw147,pw148,pw149]⟩

private def pw150 := cornerPower qLo qHi (1366787/33554432:ℚ) (62636052307,62636052312) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (32824067/33554432:ℚ) (9657210970269,9657210970274) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (27993341/33554432:ℚ) (7503625092747,7503625092765) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (7658243/33554432:ℚ) (961734450271,961734450289) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw145,pw15,![pw150,pw151,pw152,pw153]⟩

private def gap16Cap : ℚ := cornerBlendUpper qHi (-27/32:ℚ) (-13/16:ℚ) pw50.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((-27/32:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw50 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw154 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.1)

private def gap17Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw154.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw154 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw155 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def shift_00010111001 : Fin 3 → ℚ := ![(125939/524288:ℚ), (3092385/8388608:ℚ), (153721/1048576:ℚ)]

private def mixed_00010111001 : ℚ := (6801/8192:ℚ)

private def form_00010111001 : CornerBilinear := cornerBilinearOf 1 shift_00010111001 mixed_00010111001

private theorem check_00010111001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010111001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010111001) (cross:=mixed_00010111001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010111001) (ps:=profiles) box_00010111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt27 pt28 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw135,pw32,pw16,pw155] (by decide +kernel) (gx:=gap16Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private theorem check_0001011100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011100 :=
  adaptiveCornerCheck_split box_0001011100 false check_00010111000 check_00010111001

private def box_0001011101 : RayRectangle := box_000101110.half false true

private def pw156 := cornerPower qLo qHi (17557/1048576:ℚ) (15306273939,15306273943) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (1000597/1048576:ℚ) (9284547161124,9284547161131) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (834411/1048576:ℚ) (6962098942349,6962098942369) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (279701/1048576:ℚ) (1231347629800,1231347629820) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw156,pw157,pw158,pw159]⟩

private def gap18Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-3/4:ℚ) pw18.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw160 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (HlawkaLower.criticalCornerPowers.2.1.2.1)

private def shift_0001011101 : Fin 3 → ℚ := ![(41107/131072:ℚ), (1796371/4194304:ℚ), (34661/65536:ℚ)]

private def mixed_0001011101 : ℚ := (85243/65536:ℚ)

private def form_0001011101 : CornerBilinear := cornerBilinearOf 1 shift_0001011101 mixed_0001011101

private theorem check_0001011101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001011101) (cross:=mixed_0001011101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001011101) (ps:=profiles) box_0001011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt29 pt25 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw160,pw32,pw16,pw95] (by decide +kernel) (gx:=gap18Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private theorem check_000101110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101110 :=
  adaptiveCornerCheck_split box_000101110 false check_0001011100 check_0001011101

private def box_000101111 : RayRectangle := box_00010111.half true true

private def box_0001011110 : RayRectangle := box_000101111.half false false

private theorem check_0001011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011110 :=
  adaptiveCornerCheck_omitted (r:=box_0001011110) (main:=1) ![⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(41152263373,41152263377),
    (1975308641971,1975308642033),
    (0,0)⟩,⟨(704262036380,704262036395),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001011111 : RayRectangle := box_000101111.half false true

private def box_00010111110 : RayRectangle := box_0001011111.half true false

private def pw161 := cornerPower qLo qHi (631287/33554432:ℚ) (18412411765,18412411769) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (33137143/33554432:ℚ) (9803609382440,9803609382445) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (27680265/33554432:ℚ) (7371050592205,7371050592223) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (6922743/33554432:ℚ) (819507793433,819507793449) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw145,pw78,![pw161,pw162,pw163,pw164]⟩

private def pw165 := cornerPower qLo qHi (187/4194304:ℚ) (1270912,1270915) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (4063419/4194304:ℚ) (9509939729449,9509939729455) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (3276613/4194304:ℚ) (6761404762233,6761404762254) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (1048763/4194304:ℚ) (1111425191503,1111425191522) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw3,pw78,![pw165,pw166,pw167,pw168]⟩

private def pw169 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.1)

private def gap19Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw169.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw169 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw170 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_00010111110 : Fin 3 → ℚ := ![(593957/1048576:ℚ), (2690739/4194304:ℚ), (258253/65536:ℚ)]

private def mixed_00010111110 : ℚ := (43793/8192:ℚ)

private def form_00010111110 : CornerBilinear := cornerBilinearOf 1 shift_00010111110 mixed_00010111110

private theorem check_00010111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010111110) (cross:=mixed_00010111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010111110) (ps:=profiles) box_00010111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt31 pt30 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw154,pw32,pw170,pw155] (by decide +kernel) (gx:=gap18Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_00010111111 : RayRectangle := box_0001011111.half true true

private theorem check_00010111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010111111 :=
  adaptiveCornerCheck_omitted (r:=box_00010111111) (main:=1) ![⟨(6762016379352,6762016379372),
    (8856253776909,8856253776931),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(13717421123,13717421127),
    (1316872427980,1316872428031),
    (0,0)⟩,⟨(1003074095170,1003074095188),
    (4761456152524,4761456152591),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011111 :=
  adaptiveCornerCheck_split box_0001011111 true check_00010111110 check_00010111111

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

private def pw171 := cornerPower qLo qHi (92581/2097152:ℚ) (71154860210,71154860216) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (1665445/2097152:ℚ) (6939782598878,6939782598898) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (1480283/2097152:ℚ) (5757297859627,5757297859651) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (1141157/2097152:ℚ) (3811702189512,3811702189540) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw22,pw41,![pw171,pw172,pw173,pw174]⟩

private def shift_000110 : Fin 3 → ℚ := ![(64539/524288:ℚ), (4056537/16777216:ℚ), (-2070183/4194304:ℚ)]

private def mixed_000110 : ℚ := (4543/16384:ℚ)

private def form_000110 : CornerBilinear := cornerBilinearOf 1 shift_000110 mixed_000110

private theorem check_000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000110) (cross:=mixed_000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000110) (ps:=profiles) box_000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt21 pt9 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw106,pw43,pw16,pw18] (by decide +kernel) (gx:=gap2Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_000111 : RayRectangle := box_00011.half true true

private def box_0001110 : RayRectangle := box_000111.half false false

private def box_00011100 : RayRectangle := box_0001110.half true false

private def pw175 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw176 := cornerPower qLo qHi (3443601/33554432:ℚ) (270949795011,270949795020) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (28609425/33554432:ℚ) (7767047985509,7767047985525) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (25916527/33554432:ℚ) (6640638825307,6640638825328) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (16026513/33554432:ℚ) (3100047400750,3100047400778) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw175,pw41,![pw176,pw177,pw178,pw179]⟩

private def pw180 := cornerPower qLo qHi (424879/33554432:ℚ) (9830101974,9830101977) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (29785007/33554432:ℚ) (8278939850347,8278939850361) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (24740945/33554432:ℚ) (6169588439373,6169588439396) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (13007791/33554432:ℚ) (2226970590940,2226970590965) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw175,pw17,![pw180,pw181,pw182,pw183]⟩

private def pw184 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.1)

private def gap20Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-5/8:ℚ) pw184.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw184 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00011100 : Fin 3 → ℚ := ![(795869/2097152:ℚ), (3838479/8388608:ℚ), (105165/262144:ℚ)]

private def mixed_00011100 : ℚ := (176289/131072:ℚ)

private def form_00011100 : CornerBilinear := cornerBilinearOf 1 shift_00011100 mixed_00011100

private theorem check_00011100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011100) (cross:=mixed_00011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011100) (ps:=profiles) box_00011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt25 pt34 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw126,pw43,pw170,pw30] (by decide +kernel) (gx:=gap20Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_00011101 : RayRectangle := box_0001110.half true true

private def pw185 := cornerPower qLo qHi (0:ℚ) (0,0) (HlawkaLower.criticalCornerPowers.1.2.2.1)

private def pw186 := cornerPower qLo qHi (33739/2097152:ℚ) (14367241638,14367241641) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (2063413/2097152:ℚ) (9746213613179,9746213613184) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (1606603/2097152:ℚ) (6555201151843,6555201151864) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (490549/2097152:ℚ) (999935184427,999935184445) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw3,pw185,![pw186,pw187,pw188,pw189]⟩

private def pw190 := cornerPower qLo qHi (2255563/33554432:ℚ) (138560519853,138560519860) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (31298869/33554432:ℚ) (8955718958834,8955718958844) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (23227083/33554432:ℚ) (5582053150772,5582053150797) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (10327349/33554432:ℚ) (1544820221333,1544820221356) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw175,pw185,![pw190,pw191,pw192,pw193]⟩

private def gap21Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap21 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_00011101 : Fin 3 → ℚ := ![(381413/2097152:ℚ), (2971479/8388608:ℚ), (-111585/262144:ℚ)]

private def mixed_00011101 : ℚ := (-30939/131072:ℚ)

private def form_00011101 : CornerBilinear := cornerBilinearOf 1 shift_00011101 mixed_00011101

private theorem check_00011101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011101) (cross:=mixed_00011101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011101) (ps:=profiles) box_00011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt36 pt35 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw160,pw32,pw170,pw106] (by decide +kernel) (gx:=gap20Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_0001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001110 :=
  adaptiveCornerCheck_split box_0001110 true check_00011100 check_00011101

private def box_0001111 : RayRectangle := box_000111.half false true

private def pw194 := cornerPower qLo qHi (2079409/16777216:ℚ) (365416152590,365416152601) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (14697807/16777216:ℚ) (8108049590292,8108049590307) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (10468017/16777216:ℚ) (4734910250175,4734910250201) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (6309199/16777216:ℚ) (2122237774854,2122237774879) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw22,pw185,![pw194,pw195,pw196,pw197]⟩

private def gap22Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-1/2:ℚ) pw30.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw30 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap23Cap : ℚ := 4*(pw17.cert.values.hi)

private theorem gap23 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_uniform pw17 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0001111 : Fin 3 → ℚ := ![(193897/2097152:ℚ), (2502689/8388608:ℚ), (-604805/2097152:ℚ)]

private def mixed_0001111 : ℚ := (29525/262144:ℚ)

private def form_0001111 : CornerBilinear := cornerBilinearOf 1 shift_0001111 mixed_0001111

private theorem check_0001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001111) (cross:=mixed_0001111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001111) (ps:=profiles) box_0001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt37 pt33 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw135,pw43,pw33,pw80] (by decide +kernel) (gx:=gap22Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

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

private def box_00100 : RayRectangle := box_0010.half true false

private def box_001000 : RayRectangle := box_00100.half false false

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

private theorem check_001000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000010 :=
  adaptiveCornerCheck_omitted (r:=box_001000010) (main:=1) ![⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(41152263373,41152263377),
    (0,0),
    (1975308641971,1975308642033)⟩,⟨(527515193131,527515193144),
    (4444444444440,4444444444509),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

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

private theorem check_00100010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100010 :=
  adaptiveCornerCheck_omitted (r:=box_00100010) (main:=1) ![⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(370370370368,370370370380),
    (0,0),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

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

private def box_001001 : RayRectangle := box_00100.half false true

private def box_0010010 : RayRectangle := box_001001.half true false

private def box_00100100 : RayRectangle := box_0010010.half false false

private def box_001001000 : RayRectangle := box_00100100.half true false

private def box_0010010000 : RayRectangle := box_001001000.half false false

private def box_00100100000 : RayRectangle := box_0010010000.half true false

private def box_001001000000 : RayRectangle := box_00100100000.half false false

private theorem check_001001000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001000000 :=
  adaptiveCornerCheck_omitted (r:=box_001001000000) (main:=1) ![⟨(6130344405266,6130344405289),
    (8451144436577,8451144436606),
    (8243344026051,8243344026083)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(13717421123,13717421127),
    (0,0),
    (1316872427980,1316872428031)⟩,⟨(1111111111109,1111111111128),
    (4761456152524,4761456152591),
    (4110497302741,4110497302810)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001001000001 : RayRectangle := box_00100100000.half false true

private def pw198 := cornerPower qLo qHi (23/32:ℚ) (5924903518724,5924903518747) (HlawkaLower.criticalCornerPowers.2.2.2.2.2.2.1)

private def pw199 := cornerPower qLo qHi (469115/16777216:ℚ) (34502847583,34502847588) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (16308101/16777216:ℚ) (9560460332251,9560460332257) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (12527739/16777216:ℚ) (6294365329549,6294365329572) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (4249477/16777216:ℚ) (1134365656294,1134365656313) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw198,pw185,![pw199,pw200,pw201,pw202]⟩

private def pw203 := cornerPower qLo qHi (1705321/33554432:ℚ) (88950353001,88950353006) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (32897687/33554432:ℚ) (9691563509732,9691563509737) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (24773993/33554432:ℚ) (6182655373199,6182655373222) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (7731863/33554432:ℚ) (976429078452,976429078470) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw198,pw78,![pw203,pw204,pw205,pw206]⟩

private def pw207 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw208 := cornerPower qLo qHi (1361581/33554432:ℚ) (62258338947,62258338952) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (32192851/33554432:ℚ) (9364526179157,9364526179164) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (24430253/33554432:ℚ) (6047242907897,6047242907921) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (9124179/33554432:ℚ) (1269447654873,1269447654894) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw207,pw185,![pw208,pw209,pw210,pw211]⟩

private def pw212 := cornerPower qLo qHi (538659/8388608:ℚ) (128863162472,128863162479) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (8112093/8388608:ℚ) (9482606600769,9482606600775) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (6043683/8388608:ℚ) (5947302180021,5947302180045) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (2082781/8388608:ℚ) (1099067369788,1099067369808) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw207,pw78,![pw212,pw213,pw214,pw215]⟩

private def pw216 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.1)

private def gap24Cap : ℚ := cornerBlendUpper qHi (-23/32:ℚ) (-11/16:ℚ) pw216.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((-23/32:ℚ):ℝ) ((-11/16:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw216 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap25Cap : ℚ := 4*(pw71.cert.values.hi)

private theorem gap25 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_uniform pw71 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_001001000001 : Fin 3 → ℚ := ![(100937/524288:ℚ), (6101913/16777216:ℚ), (-839975/524288:ℚ)]

private def mixed_001001000001 : ℚ := (-6491/4096:ℚ)

private def form_001001000001 : CornerBilinear := cornerBilinearOf 1 shift_001001000001 mixed_001001000001

private theorem check_001001000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001001000001) (cross:=mixed_001001000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001001000001) (ps:=profiles) box_001001000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt40 pt41 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw160,pw32,pw18,pw155] (by decide +kernel) (gx:=gap24Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private theorem check_00100100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100000 :=
  adaptiveCornerCheck_split box_00100100000 false check_001001000000 check_001001000001

private def box_00100100001 : RayRectangle := box_0010010000.half true true

private theorem check_00100100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100001 :=
  adaptiveCornerCheck_omitted (r:=box_00100100001) (main:=1) ![⟨(5924903518724,5924903518747),
    (8451144436577,8451144436606),
    (8031758343689,8031758343724)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(1003074095170,1003074095188),
    (4761456152524,4761456152591),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010000 :=
  adaptiveCornerCheck_split box_0010010000 true check_00100100000 check_00100100001

private def box_0010010001 : RayRectangle := box_001001000.half false true

private def pw217 := cornerPower qLo qHi (1488705/16777216:ℚ) (215159296867,215159296875) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (16337087/16777216:ℚ) (9587407203492,9587407203498) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (11974465/16777216:ℚ) (5859497937699,5859497937723) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (3754175/16777216:ℚ) (932070688775,932070688793) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw207,pw15,![pw217,pw218,pw219,pw220]⟩

private def pw221 := cornerPower qLo qHi (245743/2097152:ℚ) (334321374489,334321374499) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (1982481/2097152:ℚ) (9147319080537,9147319080546) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (1425391/2097152:ℚ) (5422609022121,5422609022146) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (540689/2097152:ℚ) (1166703528161,1166703528181) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw175,pw15,![pw221,pw222,pw223,pw224]⟩

private def gap26Cap : ℚ := cornerBlendUpper qHi (-11/16:ℚ) (-5/8:ℚ) pw184.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((-11/16:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw184 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap27Cap : ℚ := 4*(pw78.cert.values.hi)

private theorem gap27 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_uniform pw78 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0010010001 : Fin 3 → ℚ := ![(77297/524288:ℚ), (5581833/16777216:ℚ), (-1232709/1048576:ℚ)]

private def mixed_0010010001 : ℚ := (-3781/4096:ℚ)

private def form_0010010001 : CornerBilinear := cornerBilinearOf 1 shift_0010010001 mixed_0010010001

private theorem check_0010010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010010001) (cross:=mixed_0010010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010010001) (ps:=profiles) box_0010010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt43 pt37 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw135,pw32,pw18,pw95] (by decide +kernel) (gx:=gap26Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private theorem check_001001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001000 :=
  adaptiveCornerCheck_split box_001001000 false check_0010010000 check_0010010001

private def box_001001001 : RayRectangle := box_00100100.half true true

private theorem check_001001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001001 :=
  adaptiveCornerCheck_omitted (r:=box_001001001) (main:=1) ![⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(899171284973,899171284991),
    (5064145854069,5064145854135),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100 :=
  adaptiveCornerCheck_split box_00100100 true check_001001000 check_001001001

private def box_00100101 : RayRectangle := box_0010010.half false true

private def pw225 := cornerPower qLo qHi (1416997/8388608:ℚ) (596898138969,596898138983) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (8020187/8388608:ℚ) (9312894074015,9312894074023) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (5611301/8388608:ℚ) (5287176493008,5287176493034) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (1728731/8388608:ℚ) (818041227578,818041227595) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw175,pw17,![pw225,pw226,pw227,pw228]⟩

private def pw229 := cornerPower qLo qHi (7698059/33554432:ℚ) (969671554447,969671554465) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (30050677/33554432:ℚ) (8396285949019,8396285949032) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (20280971/33554432:ℚ) (4502256987399,4502256987426) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (9079157/33554432:ℚ) (1259533924190,1259533924211) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw22,pw17,![pw229,pw230,pw231,pw232]⟩

private def gap28Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap28 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_00100101 : Fin 3 → ℚ := ![(193897/2097152:ℚ), (2502689/8388608:ℚ), (-1949353/2097152:ℚ)]

private def mixed_00100101 : ℚ := (-3963/8192:ℚ)

private def form_00100101 : CornerBilinear := cornerBilinearOf 1 shift_00100101 mixed_00100101

private theorem check_00100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100101) (cross:=mixed_00100101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100101) (ps:=profiles) box_00100101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt45 pt38 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw105,pw19,pw31,pw106] (by decide +kernel) (gx:=gap22Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private theorem check_0010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010 :=
  adaptiveCornerCheck_split box_0010010 false check_00100100 check_00100101

private def box_0010011 : RayRectangle := box_001001.half true true

private def box_00100110 : RayRectangle := box_0010011.half false false

private theorem check_00100110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100110 :=
  adaptiveCornerCheck_omitted (r:=box_00100110) (main:=1) ![⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(370370370368,370370370380),
    (4444444444440,4444444444509),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00100111 : RayRectangle := box_0010011.half false true

private theorem check_00100111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100111 :=
  adaptiveCornerCheck_omitted (r:=box_00100111) (main:=1) ![⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(1111111111109,1111111111128),
    (5634096291049,5634096291111),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010011 :=
  adaptiveCornerCheck_split box_0010011 false check_00100110 check_00100111

private theorem check_001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001 :=
  adaptiveCornerCheck_split box_001001 true check_0010010 check_0010011

private theorem check_00100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100 :=
  adaptiveCornerCheck_split box_00100 false check_001000 check_001001

private def box_00101 : RayRectangle := box_0010.half true true

private def box_001010 : RayRectangle := box_00101.half false false

private def box_0010100 : RayRectangle := box_001010.half false false

private def box_00101000 : RayRectangle := box_0010100.half false false

private def pw233 := cornerPower qLo qHi (6206277/33554432:ℚ) (689209550240,689209550256) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (35736763/33554432:ℚ) (11050272977830,11050272977841) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (31372101/33554432:ℚ) (8988953424822,8988953424832) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw0,pw41,![pw233,pw234,pw235,pw233]⟩

private def pw236 := cornerPower qLo qHi (13361613/33554432:ℚ) (2323741190393,2323741190419) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (36970035/33554432:ℚ) (11660760458353,11660760458368) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (30138829/33554432:ℚ) (8435357119879,8435357119892) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw0,pw22,![pw236,pw237,pw238,pw236]⟩

private def pw239 := cornerPower qLo qHi (7106113/33554432:ℚ) (854178417535,854178417552) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (34836927/33554432:ℚ) (10612530586495,10612530586502) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (30174785/33554432:ℚ) (8451312933367,8451312933380) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (5008961/33554432:ℚ) (490701541148,490701541161) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw62,pw41,![pw239,pw240,pw241,pw242]⟩

private def pw243 := cornerPower qLo qHi (3579115/8388608:ℚ) (2592386728038,2592386728065) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (9003797/8388608:ℚ) (11187037188417,11187037188429) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (7249131/8388608:ℚ) (7934272521568,7934272521583) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (3054827/8388608:ℚ) (2016841422974,2016841422999) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw62,pw22,![pw243,pw244,pw245,pw246]⟩

private def gap29Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-15/16:ℚ) pw43.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap30Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw105.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw105 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw247 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.1)

private def shift_00101000 : Fin 3 → ℚ := ![(203751/1048576:ℚ), (4209075/16777216:ℚ), (-480151/524288:ℚ)]

private def mixed_00101000 : ℚ := (-55011/262144:ℚ)

private def form_00101000 : CornerBilinear := cornerBilinearOf 1 shift_00101000 mixed_00101000

private theorem check_00101000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00101000) (cross:=mixed_00101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00101000) (ps:=profiles) box_00101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt48 pt49 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw247,pw43,pw106] (by decide +kernel) (gx:=gap29Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private def box_00101001 : RayRectangle := box_0010100.half false true

private theorem check_00101001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00101001 :=
  adaptiveCornerCheck_omitted (r:=box_00101001) (main:=1) ![⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(1339159542896,1339159542917),
    (2962962962958,2962962963027),
    (6165745954114,6165745954171)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010100 :=
  adaptiveCornerCheck_split box_0010100 false check_00101000 check_00101001

private def box_0010101 : RayRectangle := box_001010.half false true

private theorem check_0010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010101 :=
  adaptiveCornerCheck_omitted (r:=box_0010101) (main:=1) ![⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(704262036380,704262036395),
    (0,0),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001010 :=
  adaptiveCornerCheck_split box_001010 false check_0010100 check_0010101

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

private def box_00110 : RayRectangle := box_0011.half false false

private def box_001100 : RayRectangle := box_00110.half false false

private def pw248 := cornerPower qLo qHi (14133727/16777216:ℚ) (7620415018892,7620415018909) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (19420705/16777216:ℚ) (12610043751361,12610043751384) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw248,pw249,pw248,pw248]⟩

private def pw250 := cornerPower qLo qHi (7639351/16777216:ℚ) (2873930580912,2873930580939) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (17526473/16777216:ℚ) (10717020970452,10717020970460) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (13930807/16777216:ℚ) (7447737982156,7447737982174) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (5542199/16777216:ℚ) (1728117056925,1728117056949) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw7,pw22,![pw250,pw251,pw252,pw253]⟩

private def pw254 := cornerPower qLo qHi (30293843/33554432:ℚ) (8504225422772,8504225422784) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (36815021/33554432:ℚ) (11583361754599,11583361754614) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (26099539/33554432:ℚ) (6715116619186,6715116619207) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw254,pw255,pw256,pw256]⟩

private def gap31Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw30.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw30 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw257 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.1)

private def shift_001100 : Fin 3 → ℚ := ![(289363/2097152:ℚ), (964783/4194304:ℚ), (-7391633/8388608:ℚ)]

private def mixed_001100 : ℚ := (-27325/262144:ℚ)

private def form_001100 : CornerBilinear := cornerBilinearOf 1 shift_001100 mixed_001100

private theorem check_001100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001100) (cross:=mixed_001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001100) (ps:=profiles) box_001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt51 pt52 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw42,pw257,pw42,pw170] (by decide +kernel) (gx:=gap0Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private def box_001101 : RayRectangle := box_00110.half false true

private theorem check_001101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001101 :=
  adaptiveCornerCheck_omitted (r:=box_001101) (main:=1) ![⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(4017478628693,4017478628721),
    (4444444444440,4444444444509),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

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

private def box_0100 : RayRectangle := box_010.half false false

private def pw258 := cornerPower qLo qHi (19145651/33554432:ℚ) (4109384026044,4109384026071) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (22797389/33554432:ℚ) (5419267836484,5419267836509) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (44311475/33554432:ℚ) (15538535371338,15538535371387) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw41,pw0,![pw258,pw258,pw259,pw260]⟩

private def pw261 := cornerPower qLo qHi (8528539/33554432:ℚ) (1140630639161,1140630639181) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (25025893/33554432:ℚ) (6282589546872,6282589546895) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (16917147/33554432:ℚ) (3377505501066,3377505501094) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (16637285/33554432:ℚ) (3289376154142,3289376154170) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw41,pw185,![pw261,pw262,pw263,pw264]⟩

private def gap32Cap : ℚ := 4*(pw22.cert.values.hi)

private theorem gap32 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_uniform pw22 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw265 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def shift_0100 : Fin 3 → ℚ := ![(-175417/4194304:ℚ), (969739/4194304:ℚ), (-5666729/8388608:ℚ)]

private def mixed_0100 : ℚ := (-109121/1048576:ℚ)

private def form_0100 : CornerBilinear := cornerBilinearOf 1 shift_0100 mixed_0100

private theorem check_0100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0100) (cross:=mixed_0100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0100) (ps:=profiles) box_0100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt38 pt54 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw31,pw42,pw50,pw265] (by decide +kernel) (gx:=gap13Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private def box_0101 : RayRectangle := box_010.half false true

private def pw266 := cornerPower qLo qHi (475773/1048576:ℚ) (2857858210847,2857858210874) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (572803/1048576:ℚ) (3835282506177,3835282506205) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (1524349/1048576:ℚ) (18093885367824,18093885367899) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw185,pw0,![pw266,pw266,pw267,pw268]⟩

private def pw269 := cornerPower qLo qHi (12853221/33554432:ℚ) (2185174024956,2185174024981) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (20701211/33554432:ℚ) (4651013010090,4651013010117) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw185,pw185,![pw269,pw270,pw269,pw270]⟩

private def pw271 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw272 := cornerPower (2-qHi) (2-qLo) (32/47:ℚ) (8525313722457,8525313722495) (by decide +kernel)

private def shift_0101 : Fin 3 → ℚ := ![(-65189/2097152:ℚ), (3923995/16777216:ℚ), (-11300741/16777216:ℚ)]

private def mixed_0101 : ℚ := (-403767/4194304:ℚ)

private def form_0101 : CornerBilinear := cornerBilinearOf 1 shift_0101 mixed_0101

private theorem check_0101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101) (cross:=mixed_0101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101) (ps:=profiles) box_0101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt54 pt55 pt56 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw271,pw18,pw216,pw272] (by decide +kernel) (gx:=gap23Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private theorem check_010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_split box_010 false check_0100 check_0101

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def box_011000 : RayRectangle := box_01100.half true false

private def pw273 := cornerPower qLo qHi (708939/2097152:ℚ) (1792459342540,1792459342563) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (1912501/2097152:ℚ) (8640855523916,8640855523928) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (1233227/2097152:ℚ) (4310507797111,4310507797139) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (339637/2097152:ℚ) (558348058916,558348058930) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw22,pw41,![pw273,pw274,pw275,pw276]⟩

private def pw277 := cornerPower qLo qHi (15670419/33554432:ℚ) (2991586651970,2991586651998) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (26272621/33554432:ℚ) (6785835015090,6785835015111) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (9495405/33554432:ℚ) (1352277639442,1352277639464) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw41,pw41,![pw277,pw278,pw277,pw279]⟩

private def gap33Cap : ℚ := 4*(pw17.cert.values.hi)

private theorem gap33 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_uniform pw17 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_011000 : Fin 3 → ℚ := ![(-175417/4194304:ℚ), (969739/4194304:ℚ), (-1452625/2097152:ℚ)]

private def mixed_011000 : ℚ := (21163/524288:ℚ)

private def form_011000 : CornerBilinear := cornerBilinearOf 1 shift_011000 mixed_011000

private theorem check_011000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011000) (cross:=mixed_011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011000) (ps:=profiles) box_011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt58 pt55 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw79,pw43,pw184,pw30] (by decide +kernel) (gx:=gap13Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private def box_011001 : RayRectangle := box_01100.half true true

private def pw280 := cornerPower qLo qHi (18804503/33554432:ℚ) (3993934147249,3993934147277) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (31527145/33554432:ℚ) (9059465965041,9059465965050) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (2027287/33554432:ℚ) (117001862583,117001862589) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw22,pw22,![pw280,pw281,pw280,pw282]⟩

private def pw283 := cornerPower qLo qHi (11501651/16777216:ℚ) (5497054050796,5497054050821) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (13664173/16777216:ℚ) (7223071606326,7223071606345) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (7307347/16777216:ℚ) (2678500145051,2678500145077) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (1081261/16777216:ℚ) (129611495753,129611495760) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw41,pw22,![pw283,pw284,pw285,pw286]⟩

private def shift_011001 : Fin 3 → ℚ := ![(-261687/4194304:ℚ), (3983689/16777216:ℚ), (-3009983/4194304:ℚ)]

private def mixed_011001 : ℚ := (32149/262144:ℚ)

private def form_011001 : CornerBilinear := cornerBilinearOf 1 shift_011001 mixed_011001

private theorem check_011001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011001) (cross:=mixed_011001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011001) (ps:=profiles) box_011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt58 pt60 pt59 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw216,pw19,pw271,pw95] (by decide +kernel) (gx:=gap13Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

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

private def pw287 := cornerPower qLo qHi (27383353/33554432:ℚ) (7246128513544,7246128513563) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (22948295/33554432:ℚ) (5476234429531,5476234429556) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (10606137/33554432:ℚ) (1611437227012,1611437227035) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (6171079/33554432:ℚ) (683024609369,683024609384) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw185,pw22,![pw287,pw288,pw289,pw290]⟩

private def gap34Cap : ℚ := 4*(pw41.cert.values.hi)

private theorem gap34 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_uniform pw41 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01110 : Fin 3 → ℚ := ![(-65189/2097152:ℚ), (3923995/16777216:ℚ), (-1535381/2097152:ℚ)]

private def mixed_01110 : ℚ := (-55369/2097152:ℚ)

private def form_01110 : CornerBilinear := cornerBilinearOf 1 shift_01110 mixed_01110

private theorem check_01110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01110) (cross:=mixed_01110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01110) (ps:=profiles) box_01110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt55 pt61 pt57 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw170,pw170,pw73,pw184] (by decide +kernel) (gx:=gap23Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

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

private def pw291 := cornerPower qLo qHi (42645279/33554432:ℚ) (14622714106439,14622714106480) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (24463585/33554432:ℚ) (6060325176254,6060325176278) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (9090847/33554432:ℚ) (1262105275027,1262105275048) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw185,pw0,![pw291,pw292,pw293,pw293]⟩

private def pw294 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw295 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pt64 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw294,pw294,pw294,pw295]⟩

private def pw296 := cornerPower qLo qHi (64790967/33554432:ℚ) (28374363479451,28374363479653) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (2317897/33554432:ℚ) (144678549821,144678549828) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw296,pw297,pw297,pw297]⟩

private def gap35Cap : ℚ := 4*(pw22.cert.values.hi)

private theorem gap35 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_uniform pw22 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap36Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap36 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw298 := cornerPower (2-qHi) (2-qLo) (16/31:ℚ) (7599480737076,7599480737133) (by decide +kernel)

private def pw299 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_1 : Fin 3 → ℚ := ![(-3841997/33554432:ℚ), (6133889/33554432:ℚ), (-24315583/33554432:ℚ)]

private def mixed_1 : ℚ := (-6894947/33554432:ℚ)

private def form_1 : CornerBilinear := cornerBilinearOf 1 shift_1 mixed_1

private theorem check_1 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1) (cross:=mixed_1)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1) (ps:=profiles) box_1 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt56 pt63 pt64 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw298,pw18,pw80,pw299] (by decide +kernel) (gx:=gap35Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private theorem check_root : AdaptiveCornerCheck 1 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 10 → Fin 4 → ℚ := ![![(247/1980:ℚ), (421/990:ℚ), (9/20:ℚ), (0:ℚ)], ![(247/2000:ℚ), (421/1000:ℚ), (891/2000:ℚ), (1/100:ℚ)], ![(1/10:ℚ), (9/20:ℚ), (9/20:ℚ), (0:ℚ)], ![(99/1000:ℚ), (891/2000:ℚ), (891/2000:ℚ), (1/100:ℚ)], ![(247/1980:ℚ), (17/40:ℚ), (1783/3960:ℚ), (0:ℚ)], ![(247/2000:ℚ), (1683/4000:ℚ), (1783/4000:ℚ), (1/100:ℚ)], ![(367/3960:ℚ), (3593/7920:ℚ), (3593/7920:ℚ), (0:ℚ)], ![(367/4000:ℚ), (3593/8000:ℚ), (3593/8000:ℚ), (1/100:ℚ)], ![(367/3960:ℚ), (17/40:ℚ), (191/396:ℚ), (0:ℚ)], ![(367/4000:ℚ), (1683/4000:ℚ), (191/400:ℚ), (1/100:ℚ)]]

def coeffs : Fin 10 → Fin 3 → ℚ := ![![(9/20:ℚ), (421/990:ℚ), (247/1980:ℚ)], ![(3719587329/8388608000:ℚ), (1777070519/4194304000:ℚ), (1114879633/8388608000:ℚ)], ![(9/20:ℚ), (9/20:ℚ), (1/10:ℚ)], ![(1859797497/4194304000:ℚ), (3759655069/8388608000:ℚ), (909357937/8388608000:ℚ)], ![(1783/3960:ℚ), (17/40:ℚ), (247/1980:ℚ)], ![(465210407/1048576000:ℚ), (3552044981/8388608000:ℚ), (1114879763/8388608000:ℚ)], ![(3593/7920:ℚ), (3593/7920:ℚ), (367/3960:ℚ)], ![(1874924979/4194304000:ℚ), (3790215093/8388608000:ℚ), (848542949/8388608000:ℚ)], ![(191/396:ℚ), (17/40:ℚ), (367/3960:ℚ)], ![(398027719/838860800:ℚ), (3559694561/8388608000:ℚ), (848636249/8388608000:ℚ)]]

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


end HlawkaExplicitHighZeroBox1011Ray1
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaExplicitHighZeroBox10101010Ray0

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

private def pw1 := cornerPower qLo qHi (7293661/8388608:ℚ) (8011660191173,8011660191188) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (9483555/8388608:ℚ) (12146434432021,12146434432040) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw1,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (HlawkaLower.criticalCornerPowers.1.1)

private def pw4 := cornerPower qLo qHi (870753/2097152:ℚ) (2482929860414,2482929860440) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (2274975/2097152:ℚ) (11376881250101,11376881250114) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (1919329/2097152:ℚ) (8689801907963,8689801907974) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (10666397/16777216:ℚ) (4877917662426,4877917662453) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (14499427/16777216:ℚ) (7935283044778,7935283044793) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (19055005/16777216:ℚ) (12235768820409,12235768820429) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw8,pw7,pw9]⟩

private def pw10 := cornerPower qLo qHi (1586703/8388608:ℚ) (714108530882,714108530897) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (6801905/8388608:ℚ) (7172562866780,7172562866799) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (5781007/8388608:ℚ) (5542849811570,5542849811595) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw12,pw12]⟩

private def pw13 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (HlawkaLower.criticalCornerPowers.1.2.2.2.1)

private def pw14 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.1)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw16 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw17 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.1)

private def shift_0000 : Fin 3 → ℚ := ![(50589/1048576:ℚ), (529993/4194304:ℚ), (-792595/1048576:ℚ)]

private def mixed_0000 : ℚ := (128307/2097152:ℚ)

private def form_0000 : CornerBilinear := cornerBilinearOf 0 shift_0000 mixed_0000

private theorem check_0000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000) (cross:=mixed_0000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000) (ps:=profiles) box_0000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw16,pw17,pw16] (by decide +kernel) (gx:=gap0Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_0001 : RayRectangle := box_000.half true true

private def box_00010 : RayRectangle := box_0001.half false false

private def box_000100 : RayRectangle := box_00010.half true false

private def pw18 := cornerPower qLo qHi (819629/4194304:ℚ) (751958868791,751958868807) (by decide +kernel)

private def pw19 := cornerPower qLo qHi (4423251/4194304:ℚ) (10878865235694,10878865235703) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (3965357/4194304:ℚ) (9148763467435,9148763467444) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw18,pw19,pw20,pw18]⟩

private def pw21 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw22 := cornerPower qLo qHi (9955097/33554432:ℚ) (1457499188326,1457499188348) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (31987943/33554432:ℚ) (9270229955029,9270229955037) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (26732313/33554432:ℚ) (6974981104458,6974981104478) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (18343705/33554432:ℚ) (3839929427121,3839929427148) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw21,pw3,![pw22,pw23,pw24,pw25]⟩

private def pw26 := cornerPower qLo qHi (2823169/33554432:ℚ) (197762836904,197762836912) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (30731263/33554432:ℚ) (8699670458644,8699670458655) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (27988993/33554432:ℚ) (7501777929882,7501777929900) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (11211777/33554432:ℚ) (1759698562916,1759698562939) (by decide +kernel)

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

private def shift_000100 : Fin 3 → ℚ := ![(499033/4194304:ℚ), (703529/4194304:ℚ), (-276045/524288:ℚ)]

private def mixed_000100 : ℚ := (15193/65536:ℚ)

private def form_000100 : CornerBilinear := cornerBilinearOf 0 shift_000100 mixed_000100

private theorem check_000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100) (cross:=mixed_000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100) (ps:=profiles) box_000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw33,pw34,pw35,pw36] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_000101 : RayRectangle := box_00010.half true true

private def box_0001010 : RayRectangle := box_000101.half true false

private def pw37 := cornerPower qLo qHi (3028431/33554432:ℚ) (221032236837,221032236846) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (34720305/33554432:ℚ) (10556276644862,10556276644869) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (32388559/33554432:ℚ) (9454917099693,9454917099700) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw0,pw30,![pw37,pw38,pw39,pw37]⟩

private def pw40 := cornerPower qLo qHi (26589/8388608:ℚ) (1094454961,1094454964) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (7366621/8388608:ℚ) (8139053846346,8139053846360) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (7313443/8388608:ℚ) (8046127738790,8046127738804) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (2070563/8388608:ℚ) (1088866118852,1088866118871) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw21,pw30,![pw40,pw41,pw42,pw43]⟩

private def pw44 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.1)

private def pw45 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw45.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw46 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def pw47 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.1)

private def pw48 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0001010 : Fin 3 → ℚ := ![(3067101/8388608:ℚ), (1658593/4194304:ℚ), (964855/2097152:ℚ)]

private def mixed_0001010 : ℚ := (149769/131072:ℚ)

private def form_0001010 : CornerBilinear := cornerBilinearOf 0 shift_0001010 mixed_0001010

private theorem check_0001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001010) (cross:=mixed_0001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001010) (ps:=profiles) box_0001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt7 pt6 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw46,pw47,pw35,pw48] (by decide +kernel) (gx:=gap1Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_0001011 : RayRectangle := box_000101.half true true

private def box_00010110 : RayRectangle := box_0001011.half false false

private def box_000101100 : RayRectangle := box_00010110.half true false

private def pw49 := cornerPower qLo qHi (1365469/33554432:ℚ) (62540347133,62540347138) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (34286115/33554432:ℚ) (10347812250314,10347812250320) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (32822749/33554432:ℚ) (9656596375825,9656596375830) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw0,pw44,![pw49,pw50,pw51,pw49]⟩

private def pw52 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.1)

private def pw53 := cornerPower qLo qHi (610037/16777216:ℚ) (52319366894,52319366899) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (16167179/16777216:ℚ) (9429851406444,9429851406451) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (15290101/16777216:ℚ) (8631989192195,8631989192207) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (2707189/16777216:ℚ) (555124782482,555124782495) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw52,pw30,![pw53,pw54,pw55,pw56]⟩

private def pw57 := cornerPower qLo qHi (62337/33554432:ℚ) (469311373,469311376) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (31519617/33554432:ℚ) (9056037606590,9056037606599) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (31394943/33554432:ℚ) (8999328974415,8999328974424) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (4131967/33554432:ℚ) (361683860199,361683860210) (by decide +kernel)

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

private def shift_000101100 : Fin 3 → ℚ := ![(8101683/16777216:ℚ), (1049897/2097152:ℚ), (1215011/524288:ℚ)]

private def mixed_000101100 : ℚ := (380551/131072:ℚ)

private def form_000101100 : CornerBilinear := cornerBilinearOf 0 shift_000101100 mixed_000101100

private theorem check_000101100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000101100) (cross:=mixed_000101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000101100) (ps:=profiles) box_000101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt9 pt10 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw63,pw47,pw64,pw65] (by decide +kernel) (gx:=gap4Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_000101101 : RayRectangle := box_00010110.half true true

private def box_0001011010 : RayRectangle := box_000101101.half false false

private def box_00010110100 : RayRectangle := box_0001011010.half true false

private def pw66 := cornerPower qLo qHi (74677/4194304:ℚ) (16871388750,16871388753) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (4250699/4194304:ℚ) (10213944482733,10213944482737) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (4137909/4194304:ℚ) (9787731664839,9787731664843) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw0,pw61,![pw66,pw67,pw68,pw66]⟩

private def pw69 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw70 := cornerPower qLo qHi (300765/16777216:ℚ) (17055903153,17055903157) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (16476451/16777216:ℚ) (9717357447140,9717357447145) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (16029405/16777216:ℚ) (9302802258071,9302802258079) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (1349341/16777216:ℚ) (184120833622,184120833630) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw69,pw44,![pw70,pw71,pw72,pw73]⟩

private def pw74 := cornerPower qLo qHi (0:ℚ) (0,0) (HlawkaLower.criticalCornerPowers.1.2.2.1)

private def pw75 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw69,pw61,![pw74,pw75,pw75,pw44]⟩

private def gap6Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-15/16:ℚ) pw17.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw76 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.1)

private def pw77 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.1)

private def gap7Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw77.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw77 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw78 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.1)

private def shift_00010110100 : Fin 3 → ℚ := ![(9712291/16777216:ℚ), (617683/1048576:ℚ), (2420603/524288:ℚ)]

private def mixed_00010110100 : ℚ := (166523/32768:ℚ)

private def form_00010110100 : CornerBilinear := cornerBilinearOf 0 shift_00010110100 mixed_00010110100

private theorem check_00010110100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00010110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010110100) (cross:=mixed_00010110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010110100) (ps:=profiles) box_00010110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt12 pt13 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw78,pw64,pw63] (by decide +kernel) (gx:=gap6Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_00010110101 : RayRectangle := box_0001011010.half true true

private def box_000101101010 : RayRectangle := box_00010110101.half true false

private def pw79 := cornerPower qLo qHi (251993/33554432:ℚ) (4295036111,4295036114) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (33826727/33554432:ℚ) (10128925014407,10128925014411) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (33282137/33554432:ℚ) (9871685545053,9871685545057) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw0,pw76,![pw79,pw80,pw81,pw79]⟩

private def pw82 := cornerPower qLo qHi (254189/33554432:ℚ) (4354511033,4354511036) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (32235757/33554432:ℚ) (9384315578754,9384315578761) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (32775955/33554432:ℚ) (9634785298118,9634785298123) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (1842963/33554432:ℚ) (100595259757,100595259763) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw69,pw76,![pw82,pw83,pw84,pw85]⟩

private def pw86 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.1)

private def pw87 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.1)

private def gap8Cap : ℚ := cornerBlendUpper qHi (-1/32:ℚ) (-1/64:ℚ) pw87.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((-1/64:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw87 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000101101010 : Fin 3 → ℚ := ![(5022309/8388608:ℚ), (158407/262144:ℚ), (1376465/262144:ℚ)]

private def mixed_000101101010 : ℚ := (45617/8192:ℚ)

private def form_000101101010 : CornerBilinear := cornerBilinearOf 0 shift_000101101010 mixed_000101101010

private theorem check_000101101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000101101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000101101010) (cross:=mixed_000101101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000101101010) (ps:=profiles) box_000101101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt15 pt14 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw77,pw78,pw64,pw62] (by decide +kernel) (gx:=gap6Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private def box_000101101011 : RayRectangle := box_00010110101.half true true

private def box_0001011010110 : RayRectangle := box_000101101011.half false false

private theorem check_0001011010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001011010110 :=
  adaptiveCornerCheck_omitted (r:=box_0001011010110) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(4572473707,4572473710),
    (877914951986,877914952028),
    (0,0)⟩,⟨(26083779124,26083779128),
    (1669361864012,1669361864069),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001011010111 : RayRectangle := box_000101101011.half false true

private def pw88 := cornerPower qLo qHi (63/64:ℚ) (9753483836499,9753483836504) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw75,pw76,![pw74,pw88,pw88,pw61]⟩

private def pw89 := cornerPower qLo qHi (109121/16777216:ℚ) (3419681691,3419681694) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (16362049/16777216:ℚ) (9610635583403,9610635583408) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (16668095/16777216:ℚ) (9897108445915,9897108445919) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (415167/16777216:ℚ) (28429052556,28429052560) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw75,pw74,![pw89,pw90,pw91,pw92]⟩

private def pw93 := cornerPower qLo qHi (534937/33554432:ℚ) (14161638551,14161638554) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (31992217/33554432:ℚ) (9272193200818,9272193200825) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (33019495/33554432:ℚ) (9748500316978,9748500316983) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (1562215/33554432:ℚ) (77413293511,77413293516) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw69,pw74,![pw93,pw94,pw95,pw96]⟩

private def gap9Cap : ℚ := cornerBlendUpper qHi (-31/32:ℚ) (-15/16:ℚ) pw17.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-31/32:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap10Cap : ℚ := 4*(pw86.cert.values.hi)

private theorem gap10 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((0:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_uniform pw86 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0001011010111 : Fin 3 → ℚ := ![(6741429/16777216:ℚ), (207593/524288:ℚ), (-236723/32768:ℚ)]

private def mixed_0001011010111 : ℚ := (-31253/4096:ℚ)

private def form_0001011010111 : CornerBilinear := cornerBilinearOf 0 shift_0001011010111 mixed_0001011010111

private theorem check_0001011010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001011010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001011010111) (cross:=mixed_0001011010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001011010111) (ps:=profiles) box_0001011010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt18 pt16 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw77,pw64,pw64,pw62] (by decide +kernel) (gx:=gap9Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_000101101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000101101011 :=
  adaptiveCornerCheck_split box_000101101011 false check_0001011010110 check_0001011010111

private theorem check_00010110101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00010110101 :=
  adaptiveCornerCheck_split box_00010110101 true check_000101101010 check_000101101011

private theorem check_0001011010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001011010 :=
  adaptiveCornerCheck_split box_0001011010 true check_00010110100 check_00010110101

private def box_0001011011 : RayRectangle := box_000101101.half false true

private def pw97 := cornerPower qLo qHi (85403/2097152:ℚ) (62611431022,62611431027) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (1920411/2097152:ℚ) (8697567566668,8697567566679) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (2011749/2097152:ℚ) (9362282361807,9362282361814) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (176741/2097152:ℚ) (198283470914,198283470923) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw52,pw74,![pw97,pw98,pw99,pw100]⟩

private def gap11Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-7/8:ℚ) pw15.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw15 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap12Cap : ℚ := 4*(pw61.cert.values.hi)

private theorem gap12 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_uniform pw61 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0001011011 : Fin 3 → ℚ := ![(1884807/8388608:ℚ), (217065/1048576:ℚ), (-2602551/1048576:ℚ)]

private def mixed_0001011011 : ℚ := (-41911/16384:ℚ)

private def form_0001011011 : CornerBilinear := cornerBilinearOf 0 shift_0001011011 mixed_0001011011

private theorem check_0001011011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001011011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001011011) (cross:=mixed_0001011011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001011011) (ps:=profiles) box_0001011011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt19 pt11 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw64,pw64,pw45] (by decide +kernel) (gx:=gap11Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private theorem check_000101101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000101101 :=
  adaptiveCornerCheck_split box_000101101 false check_0001011010 check_0001011011

private theorem check_00010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00010110 :=
  adaptiveCornerCheck_split box_00010110 true check_000101100 check_000101101

private def box_00010111 : RayRectangle := box_0001011.half false true

private def pw101 := cornerPower qLo qHi (1520111/16777216:ℚ) (222397767873,222397767882) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (14103023/16777216:ℚ) (7594193384349,7594193384366) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (15257105/16777216:ℚ) (8602483450482,8602483450494) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (2674193/16777216:ℚ) (544439186848,544439186861) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw21,pw74,![pw101,pw102,pw103,pw104]⟩

private def gap13Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw31.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw31 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap14Cap : ℚ := 4*(pw44.cert.values.hi)

private theorem gap14 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_uniform pw44 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_00010111 : Fin 3 → ℚ := ![(1847175/8388608:ℚ), (211689/1048576:ℚ), (-1460389/1048576:ℚ)]

private def mixed_00010111 : ℚ := (-21709/16384:ℚ)

private def form_00010111 : CornerBilinear := cornerBilinearOf 0 shift_00010111 mixed_00010111

private theorem check_00010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010111) (cross:=mixed_00010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010111) (ps:=profiles) box_00010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt20 pt8 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw63,pw35,pw35,pw32] (by decide +kernel) (gx:=gap13Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_0001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001011 :=
  adaptiveCornerCheck_split box_0001011 false check_00010110 check_00010111

private theorem check_000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000101 :=
  adaptiveCornerCheck_split box_000101 true check_0001010 check_0001011

private theorem check_00010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00010 :=
  adaptiveCornerCheck_split box_00010 true check_000100 check_000101

private def box_00011 : RayRectangle := box_0001.half false true

private def pw105 := cornerPower qLo qHi (6652717/33554432:ℚ) (769424954867,769424954883) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (23429933/33554432:ℚ) (5659517145063,5659517145088) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (26901715/33554432:ℚ) (7045166623590,7045166623610) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (10124499/33554432:ℚ) (1497004132904,1497004132926) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw3,pw74,![pw105,pw106,pw107,pw108]⟩

private def gap15Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap16Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap16 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw109 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (HlawkaLower.criticalCornerPowers.2.1.2.2.1)

private def pw110 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.1)

private def shift_00011 : Fin 3 → ℚ := ![(2899509/16777216:ℚ), (581809/4194304:ℚ), (-4619341/8388608:ℚ)]

private def mixed_00011 : ℚ := (-2105/1048576:ℚ)

private def form_00011 : CornerBilinear := cornerBilinearOf 0 shift_00011 mixed_00011

private theorem check_00011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011) (cross:=mixed_00011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011) (ps:=profiles) box_00011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt21 pt3 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw109,pw35,pw17,pw110] (by decide +kernel) (gx:=gap15Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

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

private def box_001000000000 : RayRectangle := box_00100000000.half true false

private def box_0010000000000 : RayRectangle := box_001000000000.half false false

private theorem check_0010000000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000000000 :=
  adaptiveCornerCheck_omitted (r:=box_0010000000000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(4572473707,4572473710),
    (0,0),
    (877914951986,877914952028)⟩,⟨(4572473707,4572473710),
    (1316872427980,1316872428031),
    (877914951986,877914952028)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010000000001 : RayRectangle := box_001000000000.half false true

private def box_00100000000010 : RayRectangle := box_0010000000001.half true false

private def pw111 := cornerPower qLo qHi (184899/16777216:ℚ) (7888304410,7888304414) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (16306755/16777216:ℚ) (9559209701858,9559209701864) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (16723389/16777216:ℚ) (9949196765248,9949196765252) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (339389/16777216:ℚ) (20655629860,20655629864) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw75,pw86,![pw111,pw112,pw113,pw114]⟩

private def pw115 := cornerPower qLo qHi (706381/33554432:ℚ) (22002707575,22002707579) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (31901517/33554432:ℚ) (9230563431470,9230563431478) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (33110195/33554432:ℚ) (9790976189042,9790976189047) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (1390771/33554432:ℚ) (64387035829,64387035835) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw69,pw86,![pw115,pw116,pw117,pw118]⟩

private def pw119 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap17Cap : ℚ := 4*(pw119.cert.values.hi)

private theorem gap17 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_uniform pw119 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_00100000000010 : Fin 3 → ℚ := ![(6741429/16777216:ℚ), (207593/524288:ℚ), (-159253/32768:ℚ)]

private def mixed_00100000000010 : ℚ := (-1243/256:ℚ)

private def form_00100000000010 : CornerBilinear := cornerBilinearOf 0 shift_00100000000010 mixed_00100000000010

private theorem check_00100000000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100000000010) (cross:=mixed_00100000000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100000000010) (ps:=profiles) box_00100000000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt23 pt19 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw77,pw64,pw64,pw62] (by decide +kernel) (gx:=gap9Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_00100000000011 : RayRectangle := box_0010000000001.half true true

private theorem check_00100000000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000000011 :=
  adaptiveCornerCheck_omitted (r:=box_00100000000011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(8694593040,8694593044),
    (585276634656,585276634690),
    (877914951986,877914952028)⟩,⟨(49598501587,49598501592),
    (1826887690105,1826887690165),
    (877914951986,877914952028)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010000000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000000001 :=
  adaptiveCornerCheck_split box_0010000000001 true check_00100000000010 check_00100000000011

private theorem check_001000000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000000000 :=
  adaptiveCornerCheck_split box_001000000000 false check_0010000000000 check_0010000000001

private def box_001000000001 : RayRectangle := box_00100000000.half true true

private theorem check_001000000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000000001 :=
  adaptiveCornerCheck_omitted (r:=box_001000000001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(26083779124,26083779128),
    (877914951986,877914952028),
    (1316872427980,1316872428031)⟩,⟨(4572473707,4572473710),
    (1669361864012,1669361864069),
    (1316872427980,1316872428031)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000000 :=
  adaptiveCornerCheck_split box_00100000000 true check_001000000000 check_001000000001

private def box_00100000001 : RayRectangle := box_0010000000.half true true

private theorem check_00100000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000001 :=
  adaptiveCornerCheck_omitted (r:=box_00100000001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(13717421123,13717421127),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000000 :=
  adaptiveCornerCheck_split box_0010000000 true check_00100000000 check_00100000001

private def box_0010000001 : RayRectangle := box_001000000.half false true

private def box_00100000010 : RayRectangle := box_0010000001.half true false

private def box_001000000100 : RayRectangle := box_00100000010.half true false

private def pw120 := cornerPower qLo qHi (883863/33554432:ℚ) (31388155747,31388155751) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (31816855/33554432:ℚ) (9191767423892,9191767423900) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (33194857/33554432:ℚ) (9830685863793,9830685863797) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (1213289/33554432:ℚ) (51858964431,51858964436) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw69,pw76,![pw120,pw121,pw122,pw123]⟩

private def pw124 := cornerPower qLo qHi (1744343/33554432:ℚ) (92197918391,92197918397) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (30580183/33554432:ℚ) (8631980691723,8631980691735) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (32334377/33554432:ℚ) (9429860188845,9429860188852) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (2449961/33554432:ℚ) (157959710552,157959710560) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw52,pw76,![pw124,pw125,pw126,pw127]⟩

private def gap18Cap : ℚ := 4*(pw86.cert.values.hi)

private theorem gap18 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_uniform pw86 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_001000000100 : Fin 3 → ℚ := ![(1884807/8388608:ℚ), (217065/1048576:ℚ), (-521317/262144:ℚ)]

private def mixed_001000000100 : ℚ := (-28969/16384:ℚ)

private def form_001000000100 : CornerBilinear := cornerBilinearOf 0 shift_001000000100 mixed_001000000100

private theorem check_001000000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000000100) (cross:=mixed_001000000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000000100) (ps:=profiles) box_001000000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt25 pt20 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw35,pw64,pw63] (by decide +kernel) (gx:=gap11Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_001000000101 : RayRectangle := box_00100000010.half true true

private def pw128 := cornerPower qLo qHi (1252373/33554432:ℚ) (54531554699,54531554704) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (31661077/33554432:ℚ) (9120540512913,9120540512921) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (33350635/33554432:ℚ) (9903906489394,9903906489397) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (844779/33554432:ℚ) (29216905224,29216905229) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw69,pw61,![pw128,pw129,pw130,pw131]⟩

private def pw132 := cornerPower qLo qHi (2130339/33554432:ℚ) (126567597914,126567597921) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (30441891/33554432:ℚ) (8570191679053,8570191679065) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (32472669/33554432:ℚ) (9493863053703,9493863053709) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (2063965/33554432:ℚ) (120374646772,120374646778) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw52,pw61,![pw132,pw133,pw134,pw135]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (1/32:ℚ) pw87.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw87 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001000000101 : Fin 3 → ℚ := ![(3616953/16777216:ℚ), (102791/524288:ℚ), (-23041/16384:ℚ)]

private def mixed_001000000101 : ℚ := (-8743/8192:ℚ)

private def form_001000000101 : CornerBilinear := cornerBilinearOf 0 shift_001000000101 mixed_001000000101

private theorem check_001000000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000000101) (cross:=mixed_001000000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000000101) (ps:=profiles) box_001000000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt27 pt26 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw63,pw35,pw64,pw63] (by decide +kernel) (gx:=gap11Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private theorem check_00100000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000010 :=
  adaptiveCornerCheck_split box_00100000010 true check_001000000100 check_001000000101

private def box_00100000011 : RayRectangle := box_0010000001.half true true

private def box_001000000110 : RayRectangle := box_00100000011.half false false

private def box_0010000001100 : RayRectangle := box_001000000110.half false false

private theorem check_0010000001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000001100 :=
  adaptiveCornerCheck_omitted (r:=box_0010000001100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8908720203670,8908720203680),
    (9629511313651,9629511313660),
    (9535302314482,9535302314493)⟩,⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(26083779124,26083779128),
    (1669361864012,1669361864069),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010000001101 : RayRectangle := box_001000000110.half false true

private def pw136 := cornerPower qLo qHi (59/64:ℚ) (8790356821163,8790356821174) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (722087/16777216:ℚ) (68349382141,68349382146) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (15664295/16777216:ℚ) (8969201594783,8969201594793) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (16579417/16777216:ℚ) (9813782466529,9813782466533) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (588633/16777216:ℚ) (49439858837,49439858841) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw136,pw61,![pw137,pw138,pw139,pw140]⟩

private def pw141 := cornerPower qLo qHi (1114241/16777216:ℚ) (135933048947,135933048954) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (15532161/16777216:ℚ) (8849581968936,8849581968946) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (16711551/16777216:ℚ) (9938036587255,9938036587258) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (196479/16777216:ℚ) (8685552936,8685552940) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw136,pw44,![pw141,pw142,pw143,pw144]⟩

private def pw145 := cornerPower qLo qHi (29/32:ℚ) (8555388077909,8555388077921) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (1639259/33554432:ℚ) (83551066203,83551066209) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (30999387/33554432:ℚ) (8820280254335,8820280254345) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (32963749/33554432:ℚ) (9722427645507,9722427645511) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (1506469/33554432:ℚ) (73080898589,73080898594) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw145,pw61,![pw146,pw147,pw148,pw149]⟩

private def pw150 := cornerPower qLo qHi (1216379/16777216:ℚ) (156205358987,156205358995) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (15372155/16777216:ℚ) (8705525176458,8705525176469) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (16609413/16777216:ℚ) (9841939001256,9841939001260) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (356485/16777216:ℚ) (22328887578,22328887582) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw145,pw44,![pw150,pw151,pw152,pw153]⟩

private def pw154 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.1)

private def gap20Cap : ℚ := cornerBlendUpper qHi (-59/64:ℚ) (-29/32:ℚ) pw154.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((-59/64:ℚ):ℝ) ((-29/32:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw154 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap21Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw77.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw77 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010000001101 : Fin 3 → ℚ := ![(1287401/4194304:ℚ), (38125/131072:ℚ), (-802289/524288:ℚ)]

private def mixed_0010000001101 : ℚ := (-9191/8192:ℚ)

private def form_0010000001101 : CornerBilinear := cornerBilinearOf 0 shift_0010000001101 mixed_0010000001101

private theorem check_0010000001101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000001101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010000001101) (cross:=mixed_0010000001101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010000001101) (ps:=profiles) box_0010000001101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt30 pt31 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw63,pw17,pw64,pw62] (by decide +kernel) (gx:=gap20Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_001000000110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000000110 :=
  adaptiveCornerCheck_split box_001000000110 false check_0010000001100 check_0010000001101

private def box_001000000111 : RayRectangle := box_00100000011.half false true

private def pw155 := cornerPower qLo qHi (355891/4194304:ℚ) (200429516759,200429516767) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (3763763/4194304:ℚ) (8422618128874,8422618128886) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (4100557/4194304:ℚ) (9648067687398,9648067687403) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (168397/4194304:ℚ) (61217608205,61217608210) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw52,pw44,![pw155,pw156,pw157,pw158]⟩

private def gap22Cap : ℚ := cornerBlendUpper qHi (-29/32:ℚ) (-7/8:ℚ) pw15.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((-29/32:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw15 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001000000111 : Fin 3 → ℚ := ![(-267227/8388608:ℚ), (-21751/262144:ℚ), (1955379/524288:ℚ)]

private def mixed_001000000111 : ℚ := (38355/8192:ℚ)

private def form_001000000111 : CornerBilinear := cornerBilinearOf 0 shift_001000000111 mixed_001000000111

private theorem check_001000000111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000000111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000000111) (cross:=mixed_001000000111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000000111) (ps:=profiles) box_001000000111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt32 pt28 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw63,pw17,pw64,pw62] (by decide +kernel) (gx:=gap22Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_00100000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000011 :=
  adaptiveCornerCheck_split box_00100000011 false check_001000000110 check_001000000111

private theorem check_0010000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000001 :=
  adaptiveCornerCheck_split box_0010000001 true check_00100000010 check_00100000011

private theorem check_001000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000000 :=
  adaptiveCornerCheck_split box_001000000 false check_0010000000 check_0010000001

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

private def box_00100000110 : RayRectangle := box_0010000011.half false false

private theorem check_00100000110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000110 :=
  adaptiveCornerCheck_omitted (r:=box_00100000110) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8790356821163,8790356821174),
    (9629511313651,9629511313660),
    (9440428223900,9440428223913)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(13717421123,13717421127),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00100000111 : RayRectangle := box_0010000011.half false true

private def box_001000001110 : RayRectangle := box_00100000111.half true false

private def pw159 := cornerPower qLo qHi (3/32:ℚ) (234754012125,234754012134) (HlawkaLower.criticalCornerPowers.2.2.2.1.1)

private def pw160 := cornerPower qLo qHi (813093/8388608:ℚ) (247492343283,247492343292) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (7628837/8388608:ℚ) (8602991946675,8602991946687) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (8361947/8388608:ℚ) (9949672952685,9949672952689) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (26661/8388608:ℚ) (1099155970,1099155973) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw145,pw159,![pw160,pw161,pw162,pw163]⟩

private def pw164 := cornerPower qLo qHi (229881/2097152:ℚ) (300770319053,300770319063) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (1868281/2097152:ℚ) (8326344175576,8326344175589) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (2063879/2097152:ℚ) (9749702471686,9749702471690) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (32263/2097152:ℚ) (13383866729,13383866733) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw52,pw159,![pw164,pw165,pw166,pw167]⟩

private def gap23Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (3/32:ℚ) pw62.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((3/32:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw62 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001000001110 : Fin 3 → ℚ := ![(289093/1048576:ℚ), (66313/262144:ℚ), (-39037/32768:ℚ)]

private def mixed_001000001110 : ℚ := (-5677/8192:ℚ)

private def form_001000001110 : CornerBilinear := cornerBilinearOf 0 shift_001000001110 mixed_001000001110

private theorem check_001000001110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000001110) (cross:=mixed_001000001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000001110) (ps:=profiles) box_001000001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt34 pt33 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw17,pw64,pw62] (by decide +kernel) (gx:=gap22Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private def box_001000001111 : RayRectangle := box_00100000111.half true true

private theorem check_001000001111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000001111 :=
  adaptiveCornerCheck_omitted (r:=box_001000001111) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8322777298077,8322777298090),
    (9440428223900,9440428223913),
    (9248618931175,9248618931191)⟩,⟨(299723761657,299723761667),
    (2504042796019,2504042796085),
    (2962962962958,2962962963027)⟩,⟨(0,0),
    (1316872427980,1316872428031),
    (1316872427980,1316872428031)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100000111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000111 :=
  adaptiveCornerCheck_split box_00100000111 true check_001000001110 check_001000001111

private theorem check_0010000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000011 :=
  adaptiveCornerCheck_split box_0010000011 false check_00100000110 check_00100000111

private theorem check_001000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000001 :=
  adaptiveCornerCheck_split box_001000001 false check_0010000010 check_0010000011

private theorem check_00100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000 :=
  adaptiveCornerCheck_split box_00100000 true check_001000000 check_001000001

private def box_00100001 : RayRectangle := box_0010000.half false true

private def box_001000010 : RayRectangle := box_00100001.half true false

private def pw168 := cornerPower qLo qHi (2350979/16777216:ℚ) (443894984443,443894984455) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (13885315/16777216:ℚ) (7409226791351,7409226791369) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (15474813/16777216:ℚ) (8797850042466,8797850042477) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (1843325/16777216:ℚ) (301879737468,301879737478) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw21,pw44,![pw168,pw169,pw170,pw171]⟩

private def gap24Cap : ℚ := 4*(pw61.cert.values.hi)

private theorem gap24 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_uniform pw61 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw172 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (HlawkaLower.criticalCornerPowers.2.2.1.2.1)

private def shift_001000010 : Fin 3 → ℚ := ![(1847175/8388608:ℚ), (211689/1048576:ℚ), (-212437/131072:ℚ)]

private def mixed_001000010 : ℚ := (-2829/2048:ℚ)

private def form_001000010 : CornerBilinear := cornerBilinearOf 0 shift_001000010 mixed_001000010

private theorem check_001000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000010) (cross:=mixed_001000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000010) (ps:=profiles) box_001000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt33 pt21 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw172,pw17,pw64,pw65] (by decide +kernel) (gx:=gap13Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_001000011 : RayRectangle := box_00100001.half true true

private def pw173 := cornerPower qLo qHi (4525111/33554432:ℚ) (417725888151,417725888163) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (29690935/33554432:ℚ) (8237534654491,8237534654505) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (33223625/33554432:ℚ) (9844192640935,9844192640939) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (330807/33554432:ℚ) (6611310234,6611310237) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw52,pw30,![pw173,pw174,pw175,pw176]⟩

private def pw177 := cornerPower qLo qHi (6304957/33554432:ℚ) (706658884189,706658884205) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (27276477/33554432:ℚ) (7201354886903,7201354886922) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (31443779/33554432:ℚ) (9021526624813,9021526624822) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (2083651/33554432:ℚ) (122199455852,122199455858) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw21,pw30,![pw177,pw178,pw179,pw180]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw62.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw62 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001000011 : Fin 3 → ℚ := ![(2099373/16777216:ℚ), (83669/1048576:ℚ), (-104519/1048576:ℚ)]

private def mixed_001000011 : ℚ := (9373/16384:ℚ)

private def form_001000011 : CornerBilinear := cornerBilinearOf 0 shift_001000011 mixed_001000011

private theorem check_001000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000011) (cross:=mixed_001000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000011) (ps:=profiles) box_001000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt37 pt36 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw46,pw154,pw64,pw45] (by decide +kernel) (gx:=gap13Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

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

private theorem check_0010001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001100 :=
  adaptiveCornerCheck_omitted (r:=box_0010001100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(527515193131,527515193144),
    (2962962962958,2962962963027),
    (3756064194031,3756064194101)⟩,⟨(0,0),
    (1975308641971,1975308642033),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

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

private def pw181 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw182 := cornerPower qLo qHi (5407289/33554432:ℚ) (553973240861,553973240875) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (28475961/33554432:ℚ) (7709697561622,7709697561638) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (32341447/33554432:ℚ) (9433128376112,9433128376119) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (884167/33554432:ℚ) (31405268390,31405268395) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw181,pw30,![pw182,pw183,pw184,pw185]⟩

private def pw186 := cornerPower qLo qHi (8941321/33554432:ℚ) (1229361569728,1229361569749) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (27815689/33554432:ℚ) (7428289899068,7428289899086) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (33001719/33554432:ℚ) (9740183598070,9740183598075) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (2649865/33554432:ℚ) (178869959152,178869959160) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw181,pw13,![pw186,pw187,pw188,pw189]⟩

private def pw190 := cornerPower qLo qHi (4937433/16777216:ℚ) (1438925508643,1438925508665) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (13326041/16777216:ℚ) (6941830905605,6941830905625) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (16034087/16777216:ℚ) (9307109347482,9307109347490) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (743129/16777216:ℚ) (71533009739,71533009745) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw21,pw13,![pw190,pw191,pw192,pw193]⟩

private def gap26Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-3/4:ℚ) pw31.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw31 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap27Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw45.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001000111 : Fin 3 → ℚ := ![(925169/4194304:ℚ), (186785/1048576:ℚ), (-1903281/2097152:ℚ)]

private def mixed_001000111 : ℚ := (-35877/131072:ℚ)

private def form_001000111 : CornerBilinear := cornerBilinearOf 0 shift_001000111 mixed_001000111

private theorem check_001000111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000111) (cross:=mixed_001000111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000111) (ps:=profiles) box_001000111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt40 pt38 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw109,pw15,pw64,pw63] (by decide +kernel) (gx:=gap26Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private theorem check_00100011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100011 :=
  adaptiveCornerCheck_split box_00100011 false check_001000110 check_001000111

private theorem check_0010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001 :=
  adaptiveCornerCheck_split box_0010001 false check_00100010 check_00100011

private theorem check_001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000 :=
  adaptiveCornerCheck_split box_001000 true check_0010000 check_0010001

private def box_001001 : RayRectangle := box_00100.half true true

private def box_0010010 : RayRectangle := box_001001.half false false

private def box_00100100 : RayRectangle := box_0010010.half false false

private def pw194 := cornerPower qLo qHi (3558703/16777216:ℚ) (856330934473,856330934490) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (16141615/16777216:ℚ) (9406229363206,9406229363213) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (17412817/16777216:ℚ) (10607078455829,10607078455837) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw194,pw195,pw196,pw194]⟩

private def pw197 := cornerPower qLo qHi (7176675/16777216:ℚ) (2602982164689,2602982164716) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (15565283/16777216:ℚ) (8879511308016,8879511308026) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (17989149/16777216:ℚ) (11168880907398,11168880907409) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw197,pw198,pw199,pw197]⟩

private def pw200 := cornerPower qLo qHi (2001207/8388608:ℚ) (1031626972889,1031626972908) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (7768375/8388608:ℚ) (8853726405035,8853726405045) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (8484553/8388608:ℚ) (10181886121299,10181886121303) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (1476919/8388608:ℚ) (637397167139,637397167154) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw69,pw13,![pw200,pw201,pw202,pw203]⟩

private def pw204 := cornerPower qLo qHi (3822117/8388608:ℚ) (2876842683712,2876842683739) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (7492133/8388608:ℚ) (8359937524490,8359937524503) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (8760795/8388608:ℚ) (10712288914448,10712288914456) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (3297829/8388608:ℚ) (2276975213132,2276975213157) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw69,pw3,![pw204,pw205,pw206,pw207]⟩

private def gap28Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw32.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw208 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.1)

private def shift_00100100 : Fin 3 → ℚ := ![(1730069/8388608:ℚ), (104425/524288:ℚ), (-475597/524288:ℚ)]

private def mixed_00100100 : ℚ := (-2981/16384:ℚ)

private def form_00100100 : CornerBilinear := cornerBilinearOf 0 shift_00100100 mixed_00100100

private theorem check_00100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100100) (cross:=mixed_00100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100100) (ps:=profiles) box_00100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt43 pt44 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw208,pw35,pw34,pw33] (by decide +kernel) (gx:=gap6Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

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

private def box_0010100 : RayRectangle := box_001010.half true false

private def pw209 := cornerPower qLo qHi (10210681/33554432:ℚ) (1517251271490,1517251271512) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (22793593/33554432:ℚ) (5417837693205,5417837693230) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (27538055/33554432:ℚ) (7311119150178,7311119150196) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (6566535/33554432:ℚ) (753686895775,753686895791) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw3,pw30,![pw209,pw210,pw211,pw212]⟩

private def gap29Cap : ℚ := 4*(pw44.cert.values.hi)

private theorem gap29 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_uniform pw44 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw213 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0010100 : Fin 3 → ℚ := ![(2899509/16777216:ℚ), (581809/4194304:ℚ), (-1023635/1048576:ℚ)]

private def mixed_0010100 : ℚ := (-293229/524288:ℚ)

private def form_0010100 : CornerBilinear := cornerBilinearOf 0 shift_0010100 mixed_0010100

private theorem check_0010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010100) (cross:=mixed_0010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010100) (ps:=profiles) box_0010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt38 pt22 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw109,pw213,pw17,pw109] (by decide +kernel) (gx:=gap15Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private def box_0010101 : RayRectangle := box_001010.half true true

private def pw214 := cornerPower qLo qHi (1712803/4194304:ℚ) (2418381931036,2418381931062) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (2761379/4194304:ℚ) (5155557046868,5155557046894) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (3530077/4194304:ℚ) (7608950906422,7608950906439) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (384349/4194304:ℚ) (226419222833,226419222841) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw214,pw215,pw216,pw217]⟩

private def shift_0010101 : Fin 3 → ℚ := ![(1045249/8388608:ℚ), (105207/2097152:ℚ), (-1238259/2097152:ℚ)]

private def mixed_0010101 : ℚ := (39083/262144:ℚ)

private def form_0010101 : CornerBilinear := cornerBilinearOf 0 shift_0010101 mixed_0010101

private theorem check_0010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010101) (cross:=mixed_0010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010101) (ps:=profiles) box_0010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt41 pt46 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw33,pw213,pw35,pw46] (by decide +kernel) (gx:=gap15Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private theorem check_001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001010 :=
  adaptiveCornerCheck_split box_001010 true check_0010100 check_0010101

private def box_001011 : RayRectangle := box_00101.half true true

private def box_0010110 : RayRectangle := box_001011.half false false

private def box_00101100 : RayRectangle := box_0010110.half false false

private def box_001011000 : RayRectangle := box_00101100.half true false

private theorem check_001011000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001011000 :=
  adaptiveCornerCheck_omitted (r:=box_001011000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5924903518724,5924903518747),
    (8451144436577,8451144436606),
    (8031758343689,8031758343724)⟩,⟨(1582545579396,1582545579418),
    (4444444444440,4444444444509),
    (5634096291049,5634096291111)⟩,⟨(41152263373,41152263377),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001011001 : RayRectangle := box_00101100.half true true

private theorem check_001011001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001011001 :=
  adaptiveCornerCheck_omitted (r:=box_001011001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5924903518724,5924903518747),
    (8451144436577,8451144436606),
    (8031758343689,8031758343724)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(527515193131,527515193144),
    (1975308641971,1975308642033),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00101100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101100 :=
  adaptiveCornerCheck_split box_00101100 true check_001011000 check_001011001

private def box_00101101 : RayRectangle := box_0010110.half false true

private def pw218 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw219 := cornerPower qLo qHi (10818163/33554432:ℚ) (1662792996969,1662792996992) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (25498227/33554432:ℚ) (6471563494228,6471563494250) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (31124877/33554432:ℚ) (8876939528346,8876939528356) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (332403/33554432:ℚ) (6661936595,6661936599) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw218,pw13,![pw219,pw220,pw221,pw222]⟩

private def pw223 := cornerPower qLo qHi (4552065/8388608:ℚ) (3795088118985,3795088119013) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (6124929/8388608:ℚ) (6074517788097,6074517788120) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (8030847/8388608:ℚ) (9332520676811,9332520676818) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (1930625/8388608:ℚ) (974555651793,974555651811) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw218,pw3,![pw223,pw224,pw225,pw226]⟩

private def pw227 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw228 := cornerPower qLo qHi (11770743/33554432:ℚ) (1900761504707,1900761504731) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (24353655/33554432:ℚ) (6017218997832,6017218997856) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (30172297/33554432:ℚ) (8450208501593,8450208501606) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (812169/33554432:ℚ) (27449635527,27449635531) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw227,pw13,![pw228,pw229,pw230,pw231]⟩

private def pw232 := cornerPower qLo qHi (9599379/16777216:ℚ) (4127465316165,4127465316193) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (11696531/16777216:ℚ) (5645407624419,5645407624443) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (15566445/16777216:ℚ) (8880561978774,8880561978784) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (3307923/16777216:ℚ) (762677095533,762677095549) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw227,pw3,![pw232,pw233,pw234,pw235]⟩

private def pw236 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.1)

private def gap30Cap : ℚ := cornerBlendUpper qHi (-11/16:ℚ) (-5/8:ℚ) pw236.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((-11/16:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw236 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw237 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw238 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.1)

private def shift_00101101 : Fin 3 → ℚ := ![(821967/4194304:ℚ), (66957/524288:ℚ), (-3612891/4194304:ℚ)]

private def mixed_00101101 : ℚ := (-18959/131072:ℚ)

private def form_00101101 : CornerBilinear := cornerBilinearOf 0 shift_00101101 mixed_00101101

private theorem check_00101101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00101101) (cross:=mixed_00101101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00101101) (ps:=profiles) box_00101101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt49 pt50 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw237,pw238,pw35,pw32] (by decide +kernel) (gx:=gap30Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private theorem check_0010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010110 :=
  adaptiveCornerCheck_split box_0010110 false check_00101100 check_00101101

private def box_0010111 : RayRectangle := box_001011.half false true

private def pw239 := cornerPower qLo qHi (10600295/16777216:ℚ) (4830091918799,4830091918826) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (14565529/16777216:ℚ) (7992697799520,7992697799535) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (2211687/16777216:ℚ) (402938693138,402938693149) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw239,pw239,pw240,pw241]⟩

private def gap31Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw242 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (HlawkaLower.criticalCornerPowers.2.2.1.1)

private def shift_0010111 : Fin 3 → ℚ := ![(1563419/8388608:ℚ), (117811/1048576:ℚ), (-1792233/2097152:ℚ)]

private def mixed_0010111 : ℚ := (-70151/524288:ℚ)

private def form_0010111 : CornerBilinear := cornerBilinearOf 0 shift_0010111 mixed_0010111

private theorem check_0010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010111) (cross:=mixed_0010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010111) (ps:=profiles) box_0010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt50 pt51 pt47 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw242,pw31,pw17,pw46] (by decide +kernel) (gx:=gap31Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private theorem check_001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001011 :=
  adaptiveCornerCheck_split box_001011 false check_0010110 check_0010111

private theorem check_00101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101 :=
  adaptiveCornerCheck_split box_00101 true check_001010 check_001011

private theorem check_0010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_split box_0010 false check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private def box_001100 : RayRectangle := box_00110.half false false

private def box_0011000 : RayRectangle := box_001100.half true false

private def pw243 := cornerPower qLo qHi (10897527/16777216:ℚ) (5046506054562,5046506054588) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (15091831/16777216:ℚ) (8455253898343,8455253898356) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (18462601/16777216:ℚ) (11638355728469,11638355728484) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw0,pw21,![pw243,pw244,pw245,pw243]⟩

private def pw246 := cornerPower qLo qHi (253597/524288:ℚ) (3162728599279,3162728599307) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (450205/524288:ℚ) (7854879177664,7854879177679) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (532835/524288:ℚ) (10259611530775,10259611530780) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (188061/524288:ℚ) (1969073296619,1969073296643) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw52,pw3,![pw246,pw247,pw248,pw249]⟩

private def pw250 := cornerPower qLo qHi (23728873/33554432:ℚ) (5774392316865,5774392316889) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (27923177/33554432:ℚ) (7473837794118,7473837794136) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (34991383/33554432:ℚ) (10687203889595,10687203889603) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (19534569/33554432:ℚ) (4242475162509,4242475162537) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw52,pw21,![pw250,pw251,pw252,pw253]⟩

private def gap32Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw14.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw254 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.1)

private def shift_0011000 : Fin 3 → ℚ := ![(1601893/8388608:ℚ), (41777/262144:ℚ), (-231443/262144:ℚ)]

private def mixed_0011000 : ℚ := (-56961/524288:ℚ)

private def form_0011000 : CornerBilinear := cornerBilinearOf 0 shift_0011000 mixed_0011000

private theorem check_0011000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011000) (cross:=mixed_0011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011000) (ps:=profiles) box_0011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt53 pt54 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw110,pw17,pw254,pw242] (by decide +kernel) (gx:=gap4Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private def box_0011001 : RayRectangle := box_001100.half true true

private def pw255 := cornerPower qLo qHi (29353759/33554432:ℚ) (8089759356246,8089759356260) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (37755105/33554432:ℚ) (12055659062562,12055659062580) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw255,pw255,pw256,pw255]⟩

private def pw257 := cornerPower qLo qHi (7846283/8388608:ℚ) (8994871970683,8994871970692) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (6797707/8388608:ℚ) (7165547880638,7165547880657) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (8930933/8388608:ℚ) (11043887282284,11043887282294) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw52,pw0,![pw257,pw258,pw259,pw258]⟩

private def gap33Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw31.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw31 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0011001 : Fin 3 → ℚ := ![(4529021/16777216:ℚ), (455995/2097152:ℚ), (-4144833/4194304:ℚ)]

private def mixed_0011001 : ℚ := (-48777/262144:ℚ)

private def form_0011001 : CornerBilinear := cornerBilinearOf 0 shift_0011001 mixed_0011001

private theorem check_0011001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011001) (cross:=mixed_0011001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011001) (ps:=profiles) box_0011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt53 pt56 pt55 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw154,pw16,pw15] (by decide +kernel) (gx:=gap4Cap) (gy:=gap33Cap)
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

private def box_0011110 : RayRectangle := box_001111.half true false

private theorem check_0011110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011110 :=
  adaptiveCornerCheck_omitted (r:=box_0011110) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩,⟨(4747636738191,4747636738218),
    (6666666666663,6666666666715),
    (8451144436577,8451144436606)⟩,⟨(704262036380,704262036395),
    (0,0),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0011111 : RayRectangle := box_001111.half true true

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
  adaptiveCornerCheck_split box_001111 true check_0011110 check_0011111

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

private def pw260 := cornerPower qLo qHi (14059903/33554432:ℚ) (2519141555936,2519141555963) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (19494529/33554432:ℚ) (4228700910510,4228700910537) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (47614335/33554432:ℚ) (17413858597942,17413858598010) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw74,pw0,![pw260,pw261,pw260,pw262]⟩

private def pw263 := cornerPower qLo qHi (225665/524288:ℚ) (2628670652406,2628670652432) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (298623/524288:ℚ) (4097898572516,4097898572543) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw74,pw74,![pw263,pw263,pw264,pw264]⟩

private def gap34Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap34 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw265 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw266 := cornerPower (2-qHi) (2-qLo) (16/23:ℚ) (8601750288023,8601750288059) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.1)

private def shift_010 : Fin 3 → ℚ := ![(36479/262144:ℚ), (598765/8388608:ℚ), (-11725247/16777216:ℚ)]

private def mixed_010 : ℚ := (-64619/1048576:ℚ)

private def form_010 : CornerBilinear := cornerBilinearOf 0 shift_010 mixed_010

private theorem check_010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010) (cross:=mixed_010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010) (ps:=profiles) box_010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt22 pt58 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw242,pw15,pw265,pw266] (by decide +kernel) (gx:=gap16Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def pw267 := cornerPower qLo qHi (2617509/8388608:ℚ) (1578785926243,1578785926265) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (4714661/8388608:ℚ) (4012175192635,4012175192662) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (5771099/8388608:ℚ) (5527800494377,5527800494402) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (3673947/8388608:ℚ) (2702094786197,2702094786224) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw13,pw74,![pw267,pw268,pw269,pw270]⟩

private def pw271 := cornerPower qLo qHi (25289595/33554432:ℚ) (6387838063917,6387838063939) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (16900987/33554432:ℚ) (3372393300089,3372393300117) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (25042053/33554432:ℚ) (6289020738638,6289020738661) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (123771/33554432:ℚ) (1391805724,1391805727) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw271,pw272,pw273,pw274]⟩

private def gap35Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap35 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01100 : Fin 3 → ℚ := ![(2489861/16777216:ℚ), (376985/4194304:ℚ), (-6702637/8388608:ℚ)]

private def mixed_01100 : ℚ := (-135843/1048576:ℚ)

private def form_01100 : CornerBilinear := cornerBilinearOf 0 shift_01100 mixed_01100

private theorem check_01100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100) (cross:=mixed_01100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100) (ps:=profiles) box_01100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt52 pt60 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw238,pw110,pw15,pw208] (by decide +kernel) (gx:=gap2Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private def box_01101 : RayRectangle := box_0110.half true true

private def pw275 := cornerPower qLo qHi (36505849/33554432:ℚ) (11429560662746,11429560662759) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (19728633/33554432:ℚ) (4309469452345,4309469452373) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (30603015/33554432:ℚ) (8642197803536,8642197803548) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw275,pw276,pw277,pw276]⟩

private def pw278 := cornerPower qLo qHi (2548137/2097152:ℚ) (13616845785791,13616845785822) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (975273/2097152:ℚ) (2971625604853,2971625604880) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (1646167/2097152:ℚ) (6812894367553,6812894367574) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw278,pw279,pw280,pw279]⟩

private def gap36Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw281 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.1)

private def shift_01101 : Fin 3 → ℚ := ![(3054551/16777216:ℚ), (280637/4194304:ℚ), (-7267327/8388608:ℚ)]

private def mixed_01101 : ℚ := (-87669/1048576:ℚ)

private def form_01101 : CornerBilinear := cornerBilinearOf 0 shift_01101 mixed_01101

private theorem check_01101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101) (cross:=mixed_01101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101) (ps:=profiles) box_01101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt52 pt62 pt61 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw281,pw242,pw17,pw237] (by decide +kernel) (gx:=gap2Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private theorem check_0110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_split box_0110 true check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half false true

private def pw282 := cornerPower qLo qHi (45154091/33554432:ℚ) (16009453094206,16009453094260) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (11599659/33554432:ℚ) (1857160327445,1857160327469) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (21954773/33554432:ℚ) (5105246514198,5105246514224) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw74,pw0,![pw282,pw283,pw284,pw283]⟩

private def gap37Cap : ℚ := 4*(pw30.cert.values.hi)

private theorem gap37 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_uniform pw30 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap38Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap38 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw285 := cornerPower (2-qHi) (2-qLo) (8/11:ℚ) (8761918193088,8761918193121) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def shift_0111 : Fin 3 → ℚ := ![(36479/262144:ℚ), (55445/1048576:ℚ), (-13934315/16777216:ℚ)]

private def mixed_0111 : ℚ := (-411375/4194304:ℚ)

private def form_0111 : CornerBilinear := cornerBilinearOf 0 shift_0111 mixed_0111

private theorem check_0111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111) (cross:=mixed_0111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111) (ps:=profiles) box_0111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt60 pt63 pt59 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw285,pw36,pw265,pw237] (by decide +kernel) (gx:=gap37Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel) hx hy)

private theorem check_011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 false check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 true check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def pw286 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw287 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pt65 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw286,pw286,pw286,pw287]⟩

private def pw288 := cornerPower qLo qHi (8222183/4194304:ℚ) (29062147577618,29062147577829) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (166425/4194304:ℚ) (60085271892,60085271897) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw288,pw289,pw289,pw289]⟩

private def gap39Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap39 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw290 := cornerPower (2-qHi) (2-qLo) (32/63:ℚ) (7549181744902,7549181744960) (by decide +kernel)

private def pw291 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_1 : Fin 3 → ℚ := ![(615061/8388608:ℚ), (-1154849/33554432:ℚ), (-12829781/16777216:ℚ)]

private def mixed_1 : ℚ := (-6537465/33554432:ℚ)

private def form_1 : CornerBilinear := cornerBilinearOf 0 shift_1 mixed_1

private theorem check_1 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1) (cross:=mixed_1)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1) (ps:=profiles) box_1 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt58 pt64 pt65 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw290,pw237,pw242,pw291] (by decide +kernel) (gx:=gap38Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel) hx hy)

private theorem check_root : AdaptiveCornerCheck 0 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 10 → Fin 4 → ℚ := ![![(367/3960:ℚ), (3593/7920:ℚ), (3593/7920:ℚ), (0:ℚ)], ![(367/4000:ℚ), (3593/8000:ℚ), (3593/8000:ℚ), (1/100:ℚ)], ![(367/3960:ℚ), (1181/2640:ℚ), (3643/7920:ℚ), (0:ℚ)], ![(367/4000:ℚ), (3543/8000:ℚ), (3643/8000:ℚ), (1/100:ℚ)], ![(607/7920:ℚ), (7313/15840:ℚ), (7313/15840:ℚ), (0:ℚ)], ![(607/8000:ℚ), (7313/16000:ℚ), (7313/16000:ℚ), (1/100:ℚ)], ![(59/660:ℚ), (1181/2640:ℚ), (1223/2640:ℚ), (0:ℚ)], ![(177/2000:ℚ), (3543/8000:ℚ), (3669/8000:ℚ), (1/100:ℚ)], ![(607/7920:ℚ), (911/1980:ℚ), (1223/2640:ℚ), (0:ℚ)], ![(607/8000:ℚ), (911/2000:ℚ), (3669/8000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 10 → Fin 3 → ℚ := ![![(3593/7920:ℚ), (3593/7920:ℚ), (367/3960:ℚ)], ![(3760388803/8388608000:ℚ), (3776740193/8388608000:ℚ), (212869751/2097152000:ℚ)], ![(3643/7920:ℚ), (1181/2640:ℚ), (367/3960:ℚ)], ![(3810649263/8388608000:ℚ), (1863238109/4194304000:ℚ), (851482519/8388608000:ℚ)], ![(7313/15840:ℚ), (7313/15840:ℚ), (607/7920:ℚ)], ![(3825510609/8388608000:ℚ), (3844615349/8388608000:ℚ), (359241021/4194304000:ℚ)], ![(1223/2640:ℚ), (1181/2640:ℚ), (59/660:ℚ)], ![(3837909879/8388608000:ℚ), (3726473823/8388608000:ℚ), (412112149/4194304000:ℚ)], ![(1223/2640:ℚ), (911/1980:ℚ), (607/7920:ℚ)], ![(3838635829/8388608000:ℚ), (3831488159/8388608000:ℚ), (179621003/2097152000:ℚ)]]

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


end HlawkaExplicitHighZeroBox10101010Ray0
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaExplicitHighZeroBox1001011Ray0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(247/1980:ℚ), (689/1760:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (689/1760:ℚ), (247/1980:ℚ)]⟩,
  ⟨![(247/2000:ℚ), (6201/16000:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(3964436539/8388608000:ℚ), (1655235399/4194304000:ℚ), (1113700663/8388608000:ℚ)]⟩,
  ⟨![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)]⟩,
  ⟨![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(3973901749/8388608000:ℚ), (3393788019/8388608000:ℚ), (127614779/1048576000:ℚ)]⟩,
  ⟨![(1799/15840:ℚ), (689/1760:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (689/1760:ℚ), (1799/15840:ℚ)]⟩,
  ⟨![(1799/16000:ℚ), (6201/16000:ℚ), (49/100:ℚ), (1/100:ℚ)],![(101588833/209715200:ℚ), (826028517/2097152000:ℚ), (255235153/2097152000:ℚ)]⟩,
  ⟨![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)]⟩,
  ⟨![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)],![(81284857/167772160:ℚ), (53064041/131072000:ℚ), (464133263/4194304000:ℚ)]⟩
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

private def pw1 := cornerPower qLo qHi (11325925/16777216:ℚ) (5364535814926,5364535814951) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (22228507/16777216:ℚ) (15619502560726,15619502560776) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw1,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (HlawkaLower.criticalCornerPowers.1.1)

private def pw4 := cornerPower qLo qHi (4180711/16777216:ℚ) (1105409207713,1105409207732) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (20985113/16777216:ℚ) (14257544969425,14257544969462) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (12569319/16777216:ℚ) (6327509253350,6327509253372) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (16508137/33554432:ℚ) (3248997712803,3248997712831) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (33823511/33554432:ℚ) (10127398762104,10127398762108) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (33285353/33554432:ℚ) (9873197460187,9873197460191) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw8,pw7,pw9]⟩

private def pw10 := cornerPower qLo qHi (654767/8388608:ℚ) (175586286296,175586286304) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (7733841/8388608:ℚ) (8791425206679,8791425206689) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (4849071/8388608:ℚ) (4194973530692,4194973530720) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw12,pw12]⟩

private def pw13 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (HlawkaLower.criticalCornerPowers.1.2.2.2.1)

private def pw14 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.1)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.1)

private def pw16 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def pw17 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw18 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.1)

private def shift_0000 : Fin 3 → ℚ := ![(41555/4194304:ℚ), (3047613/8388608:ℚ), (-2549551/4194304:ℚ)]

private def mixed_0000 : ℚ := (401359/4194304:ℚ)

private def form_0000 : CornerBilinear := cornerBilinearOf 0 shift_0000 mixed_0000

private theorem check_0000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000) (cross:=mixed_0000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000) (ps:=profiles) box_0000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw16,pw17,pw18] (by decide +kernel) (gx:=gap0Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_0001 : RayRectangle := box_000.half true true

private def pw19 := cornerPower qLo qHi (0:ℚ) (0,0) (HlawkaLower.criticalCornerPowers.1.2.2.1)

private def pw20 := cornerPower qLo qHi (1667775/16777216:ℚ) (257599155134,257599155143) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (18444991/16777216:ℚ) (11620766131009,11620766131023) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (15109441/16777216:ℚ) (8470896581039,8470896581052) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw19,![pw20,pw21,pw22,pw20]⟩

private def pw23 := cornerPower qLo qHi (9454077/33554432:ℚ) (1342960937314,1342960937336) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (26231293/33554432:ℚ) (6768924245452,6768924245473) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (24100355/33554432:ℚ) (5918327087001,5918327087025) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (7323139/33554432:ℚ) (895893520710,895893520728) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw19,![pw23,pw24,pw25,pw26]⟩

private def gap1Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw27 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (HlawkaLower.criticalCornerPowers.2.1.2.2.1)

private def pw28 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.1)

private def pw29 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw30 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0001 : Fin 3 → ℚ := ![(301153/4194304:ℚ), (2270081/8388608:ℚ), (-2030355/4194304:ℚ)]

private def mixed_0001 : ℚ := (-376173/4194304:ℚ)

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

private def pw32 := cornerPower qLo qHi (6600409/33554432:ℚ) (759858448933,759858448949) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (35960537/33554432:ℚ) (11160143295783,11160143295794) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (31148327/33554432:ℚ) (8887542146889,8887542146899) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw0,pw31,![pw32,pw33,pw34,pw32]⟩

private def pw35 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw36 := cornerPower qLo qHi (3146835/16777216:ℚ) (704654884264,704654884279) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (15729747/16777216:ℚ) (9028673927116,9028673927126) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (13630381/16777216:ℚ) (7194780032814,7194780032833) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (1047469/16777216:ℚ) (123250277053,123250277060) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw35,pw19,![pw36,pw37,pw38,pw39]⟩

private def pw40 := cornerPower qLo qHi (9558539/33554432:ℚ) (1366555976859,1366555976880) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (30530059/33554432:ℚ) (8609566308525,8609566308537) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (28190197/33554432:ℚ) (7587431170302,7587431170319) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (1169931/33554432:ℚ) (48952522380,48952522384) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw35,pw31,![pw40,pw41,pw42,pw43]⟩

private def gap2Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw17.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw44 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.1)

private def gap3Cap : ℚ := 4*(pw44.cert.values.hi)

private theorem gap3 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_uniform pw44 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw45 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.1)

private def pw46 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.1)

private def pw47 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0010000 : Fin 3 → ℚ := ![(804593/8388608:ℚ), (154523/524288:ℚ), (-1167747/2097152:ℚ)]

private def mixed_0010000 : ℚ := (-5/262144:ℚ)

private def form_0010000 : CornerBilinear := cornerBilinearOf 0 shift_0010000 mixed_0010000

private theorem check_0010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010000) (cross:=mixed_0010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010000) (ps:=profiles) box_0010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt6 pt7 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw45,pw46,pw47] (by decide +kernel) (gx:=gap2Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_0010001 : RayRectangle := box_001000.half true true

private def pw48 := cornerPower qLo qHi (10013475/33554432:ℚ) (1471069026506,1471069026528) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (35179299/33554432:ℚ) (10778314059337,10778314059346) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (31929565/33554432:ℚ) (9243429605380,9243429605388) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw48,pw49,pw50,pw48]⟩

private def pw51 := cornerPower qLo qHi (1623917/4194304:ℚ) (2222507178020,2222507178045) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (3721069/4194304:ℚ) (8271691758085,8271691758099) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (3618963/4194304:ℚ) (7914843291476,7914843291491) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (575341/4194304:ℚ) (429139055910,429139055922) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw35,pw13,![pw51,pw52,pw53,pw54]⟩

private def pw55 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap4Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw55.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw55 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw56 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw57 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw58 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.1)

private def shift_0010001 : Fin 3 → ℚ := ![(1836277/16777216:ℚ), (1255905/4194304:ℚ), (-697419/1048576:ℚ)]

private def mixed_0010001 : ℚ := (-19731/524288:ℚ)

private def form_0010001 : CornerBilinear := cornerBilinearOf 0 shift_0010001 mixed_0010001

private theorem check_0010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010001) (cross:=mixed_0010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010001) (ps:=profiles) box_0010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt9 pt8 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw56,pw57,pw58,pw27] (by decide +kernel) (gx:=gap2Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private theorem check_001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000 :=
  adaptiveCornerCheck_split box_001000 true check_0010000 check_0010001

private def box_001001 : RayRectangle := box_00100.half false true

private def pw59 := cornerPower qLo qHi (8226887/16777216:ℚ) (3232056088156,3232056088183) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (12421191/16777216:ℚ) (6209728264991,6209728265014) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (12744633/16777216:ℚ) (6467959118494,6467959118515) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (161721/16777216:ℚ) (6379539553,6379539556) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw59,pw60,pw61,pw62]⟩

private def gap5Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap6Cap : ℚ := 4*(pw31.cert.values.hi)

private theorem gap6 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_uniform pw31 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw63 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_001001 : Fin 3 → ℚ := ![(1002325/16777216:ℚ), (1033897/4194304:ℚ), (-3409455/4194304:ℚ)]

private def mixed_001001 : ℚ := (-302031/1048576:ℚ)

private def form_001001 : CornerBilinear := cornerBilinearOf 0 shift_001001 mixed_001001

private theorem check_001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001001) (cross:=mixed_001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001001) (ps:=profiles) box_001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt10 pt5 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw14,pw58,pw63,pw47] (by decide +kernel) (gx:=gap5Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_00100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100 :=
  adaptiveCornerCheck_split box_00100 false check_001000 check_001001

private def box_00101 : RayRectangle := box_0010.half true true

private def box_001010 : RayRectangle := box_00101.half false false

private def box_0010100 : RayRectangle := box_001010.half false false

private def box_00101000 : RayRectangle := box_0010100.half true false

private def pw64 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.1)

private def pw65 := cornerPower qLo qHi (13514535/33554432:ℚ) (2366034033181,2366034033207) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (34486055/33554432:ℚ) (10443617311439,10443617311445) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (32622809/33554432:ℚ) (9563530021713,9563530021719) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw0,pw64,![pw65,pw66,pw67,pw65]⟩

private def pw68 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.1)

private def pw69 := cornerPower qLo qHi (5676525/16777216:ℚ) (1794971109831,1794971109855) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (16162285/16777216:ℚ) (9425327484486,9425327484493) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (15294995/16777216:ℚ) (8636368688292,8636368688304) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (3579373/16777216:ℚ) (864227639708,864227639725) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw68,pw13,![pw69,pw70,pw71,pw72]⟩

private def pw73 := cornerPower qLo qHi (7418597/16777216:ℚ) (2743419841057,2743419841084) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (15807205/16777216:ℚ) (9099242628650,9099242628659) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (15650075/16777216:ℚ) (8956299917363,8956299917373) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (5321445/16777216:ℚ) (1620296695747,1620296695770) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw68,pw64,![pw73,pw74,pw75,pw76]⟩

private def gap7Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-7/8:ℚ) pw63.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw63 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw77 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap8Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw77.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw77 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw78 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.1)

private def pw79 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.1)

private def shift_00101000 : Fin 3 → ℚ := ![(2778605/16777216:ℚ), (723745/2097152:ℚ), (-317145/524288:ℚ)]

private def mixed_00101000 : ℚ := (4229/65536:ℚ)

private def form_00101000 : CornerBilinear := cornerBilinearOf 0 shift_00101000 mixed_00101000

private theorem check_00101000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00101000) (cross:=mixed_00101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00101000) (ps:=profiles) box_00101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt12 pt13 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw78,pw79,pw18,pw56] (by decide +kernel) (gx:=gap7Cap) (gy:=gap8Cap)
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

private def pw80 := cornerPower qLo qHi (4677837/8388608:ℚ) (3962620470931,3962620470959) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (7823565/8388608:ℚ) (8953628802330,8953628802340) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (7905075/8388608:ℚ) (9101929693295,9101929693303) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (3629261/8388608:ℚ) (2650189950909,2650189950936) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw68,pw3,![pw80,pw81,pw82,pw83]⟩

private def pw84 := cornerPower qLo qHi (20179529/33554432:ℚ) (4466616627789,4466616627816) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (28568137/33554432:ℚ) (7749289484405,7749289484422) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (30152119/33554432:ℚ) (8441253385999,8441253386012) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (11790921/33554432:ℚ) (1905928505195,1905928505220) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw35,pw3,![pw84,pw85,pw86,pw87]⟩

private def gap9Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw17.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap10Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw77.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw77 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw88 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.1)

private def pw89 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.1)

private def shift_0010101 : Fin 3 → ℚ := ![(123727/16777216:ℚ), (288761/2097152:ℚ), (-1973259/4194304:ℚ)]

private def mixed_0010101 : ℚ := (170105/524288:ℚ)

private def form_0010101 : CornerBilinear := cornerBilinearOf 0 shift_0010101 mixed_0010101

private theorem check_0010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010101) (cross:=mixed_0010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010101) (ps:=profiles) box_0010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt15 pt10 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw58,pw58,pw89] (by decide +kernel) (gx:=gap9Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001010 :=
  adaptiveCornerCheck_split box_001010 false check_0010100 check_0010101

private def box_001011 : RayRectangle := box_00101.half false true

private def pw90 := cornerPower qLo qHi (11784569/16777216:ℚ) (5712904151846,5712904151870) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (13381255/16777216:ℚ) (6987473126111,6987473126131) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (3395961/16777216:ℚ) (795098346742,795098346759) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw90,pw90,pw91,pw92]⟩

private def pw93 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.1)

private def pw94 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_001011 : Fin 3 → ℚ := ![(23017/1048576:ℚ), (659037/4194304:ℚ), (-1387701/2097152:ℚ)]

private def mixed_001011 : ℚ := (72829/1048576:ℚ)

private def form_001011 : CornerBilinear := cornerBilinearOf 0 shift_001011 mixed_001011

private theorem check_001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001011) (cross:=mixed_001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001011) (ps:=profiles) box_001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt16 pt11 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw93,pw29,pw29,pw94] (by decide +kernel) (gx:=gap5Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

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

private def box_0011001 : RayRectangle := box_001100.half false true

private def pw95 := cornerPower qLo qHi (26017843/33554432:ℚ) (6681832079949,6681832079970) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (30212147/33554432:ℚ) (8467904459252,8467904459265) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (32702413/33554432:ℚ) (9600543550581,9600543550587) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (21823539/33554432:ℚ) (5056963702459,5056963702485) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw68,pw35,![pw95,pw96,pw97,pw98]⟩

private def pw99 := cornerPower qLo qHi (13670427/16777216:ℚ) (7228312116480,7228312116499) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (15689701/16777216:ℚ) (8992269286647,8992269286657) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (9476123/16777216:ℚ) (4043783636587,4043783636615) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw35,pw35,![pw99,pw99,pw100,pw101]⟩

private def gap11Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw14.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw102 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw103 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (HlawkaLower.criticalCornerPowers.2.2.1.1)

private def shift_0011001 : Fin 3 → ℚ := ![(369211/16777216:ℚ), (338631/2097152:ℚ), (-2096001/4194304:ℚ)]

private def mixed_0011001 : ℚ := (72585/262144:ℚ)

private def form_0011001 : CornerBilinear := cornerBilinearOf 0 shift_0011001 mixed_0011001

private theorem check_0011001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011001) (cross:=mixed_0011001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011001) (ps:=profiles) box_0011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt18 pt16 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw46,pw18,pw103] (by decide +kernel) (gx:=gap9Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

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

private def box_0011010010 : RayRectangle := box_001101001.half false false

private def box_00110100100 : RayRectangle := box_0011010010.half true false

private theorem check_00110100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110100100 :=
  adaptiveCornerCheck_omitted (r:=box_00110100100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(8555388077909,8555388077921),
    (9248618931175,9248618931191),
    (9629511313651,9629511313660)⟩,⟨(8322777298077,8322777298090),
    (9053944576526,9053944576545),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00110100101 : RayRectangle := box_0011010010.half true true

private def box_001101001010 : RayRectangle := box_00110100101.half false false

private def pw104 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw105 := cornerPower qLo qHi (15560145/16777216:ℚ) (8874866121021,8874866121031) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (16608721/16777216:ℚ) (9841289101792,9841289101796) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (16945711/16777216:ℚ) (10159646052785,10159646052789) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw0,pw104,![pw105,pw106,pw107,pw105]⟩

private def pw108 := cornerPower qLo qHi (32975059/33554432:ℚ) (9727715302750,9727715302755) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (34133805/33554432:ℚ) (10275048901153,10275048901158) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw108,pw108,pw109,pw108]⟩

private def pw110 := cornerPower qLo qHi (63/64:ℚ) (9753483836499,9753483836504) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (3915737/4194304:ℚ) (8967979179992,8967979180002) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (4112345/4194304:ℚ) (9692064525436,9692064525441) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (4210727/4194304:ℚ) (10062131006793,10062131006796) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (3850201/4194304:ℚ) (8731254317429,8731254317440) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw110,pw104,![pw111,pw112,pw113,pw114]⟩

private def pw115 := cornerPower qLo qHi (8296951/8388608:ℚ) (9827375475776,9827375475780) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (8165879/8388608:ℚ) (9582450992051,9582450992057) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (8480265/8388608:ℚ) (10173731405472,10173731405477) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw110,pw0,![pw115,pw116,pw117,pw116]⟩

private def pw118 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.1)

private def pw119 := cornerPower (2-qHi) (2-qLo) (64/63:ℚ) (10065575659940,10065575659944) (by decide +kernel)

private def gap12Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-63/64:ℚ) pw119.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-63/64:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw119 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw120 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.1)

private def gap13Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (1:ℚ) pw46.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw46 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw121 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.1)

private def shift_001101001010 : Fin 3 → ℚ := ![(7173117/16777216:ℚ), (163623/262144:ℚ), (-1263089/1048576:ℚ)]

private def mixed_001101001010 : ℚ := (-7139/16384:ℚ)

private def form_001101001010 : CornerBilinear := cornerBilinearOf 0 shift_001101001010 mixed_001101001010

private theorem check_001101001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001101001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001101001010) (cross:=mixed_001101001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001101001010) (ps:=profiles) box_001101001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt21 pt22 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw18,pw121,pw18] (by decide +kernel) (gx:=gap12Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_001101001011 : RayRectangle := box_00110100101.half false true

private theorem check_001101001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001101001011 :=
  adaptiveCornerCheck_omitted (r:=box_001101001011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9631079216065,9631079216070),
    (9908301040253,9908301040258),
    (9815995952123,9815995952130)⟩,⟨(9509246078619,9509246078626),
    (9629511313651,9629511313660),
    (10000000000000,10000000000000)⟩,⟨(9147194757498,9147194757506),
    (9440428223900,9440428223913),
    (9908301040253,9908301040258)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00110100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110100101 :=
  adaptiveCornerCheck_split box_00110100101 false check_001101001010 check_001101001011

private theorem check_0011010010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011010010 :=
  adaptiveCornerCheck_split box_0011010010 true check_00110100100 check_00110100101

private def box_0011010011 : RayRectangle := box_001101001.half false true

private theorem check_0011010011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011010011 :=
  adaptiveCornerCheck_omitted (r:=box_0011010011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(9027666856548,9027666856557),
    (9248618931175,9248618931191),
    (10000000000000,10000000000000)⟩,⟨(8322777298077,8322777298090),
    (8856253776909,8856253776931),
    (9815995952123,9815995952130)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001101001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001101001 :=
  adaptiveCornerCheck_split box_001101001 false check_0011010010 check_0011010011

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
  adaptiveCornerCheck_split box_001101 false check_0011010 check_0011011

private theorem check_00110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_split box_00110 true check_001100 check_001101

private def box_00111 : RayRectangle := box_0011.half false true

private def pw122 := cornerPower qLo qHi (4387185/4194304:ℚ) (10738609426044,10738609426052) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (3338609/4194304:ℚ) (6965289622028,6965289622048) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (4001423/4194304:ℚ) (9280999376758,9280999376766) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw35,pw0,![pw122,pw123,pw124,pw123]⟩

private def pw125 := cornerPower qLo qHi (19300337/16777216:ℚ) (12486394079756,12486394079777) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (10911729/16777216:ℚ) (5056933953745,5056933953771) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (14254095/16777216:ℚ) (7723532221678,7723532221695) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw125,pw126,pw127,pw126]⟩

private def gap14Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw128 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw129 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def shift_00111 : Fin 3 → ℚ := ![(843783/8388608:ℚ), (114785/524288:ℚ), (-3435049/4194304:ℚ)]

private def mixed_00111 : ℚ := (-113585/2097152:ℚ)

private def form_00111 : CornerBilinear := cornerBilinearOf 0 shift_00111 mixed_00111

private theorem check_00111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111) (cross:=mixed_00111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111) (ps:=profiles) box_00111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt24 pt17 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw128,pw63,pw58,pw129] (by decide +kernel) (gx:=gap5Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_0011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011 :=
  adaptiveCornerCheck_split box_0011 false check_00110 check_00111

private theorem check_001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001 :=
  adaptiveCornerCheck_split box_001 true check_0010 check_0011

private theorem check_00 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_split box_00 true check_000 check_001

private def box_01 : RayRectangle := box_0.half false true

private def box_010 : RayRectangle := box_01.half true false

private def pw130 := cornerPower qLo qHi (2711443/8388608:ℚ) (1669523976564,1669523976587) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (5677165/8388608:ℚ) (5385875627200,5385875627226) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (11100051/8388608:ℚ) (15587879178828,15587879178878) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw19,pw0,![pw130,pw131,pw130,pw132]⟩

private def pw133 := cornerPower qLo qHi (16142851/33554432:ℚ) (3135790322651,3135790322678) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (17411581/33554432:ℚ) (3535295046859,3535295046886) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw19,pw19,![pw133,pw133,pw134,pw134]⟩

private def gap15Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap15 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_010 : Fin 3 → ℚ := ![(634365/16777216:ℚ), (849917/4194304:ℚ), (-10211407/16777216:ℚ)]

private def mixed_010 : ℚ := (-1026409/8388608:ℚ)

private def form_010 : CornerBilinear := cornerBilinearOf 0 shift_010 mixed_010

private theorem check_010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010) (cross:=mixed_010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010) (ps:=profiles) box_010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt5 pt26 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw14,pw121,pw93,pw16] (by decide +kernel) (gx:=gap1Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def pw135 := cornerPower qLo qHi (6366991/16777216:ℚ) (2153131269224,2153131269250) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (10561295/16777216:ℚ) (4801956510836,4801956510863) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (10410225/16777216:ℚ) (4693545379296,4693545379322) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (6215921/16777216:ℚ) (2072723306838,2072723306862) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw13,pw19,![pw135,pw136,pw137,pw138]⟩

private def pw139 := cornerPower qLo qHi (6774753/8388608:ℚ) (7127235865548,7127235865567) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (4677601/8388608:ℚ) (3962303614898,3962303614926) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (5808159/8388608:ℚ) (5584168471994,5584168472019) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (483297/8388608:ℚ) (108511891772,108511891778) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw139,pw140,pw141,pw142]⟩

private def gap16Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw77.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw77 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap17Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap17 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01100 : Fin 3 → ℚ := ![(763329/16777216:ℚ), (914399/4194304:ℚ), (-6226391/8388608:ℚ)]

private def mixed_01100 : ℚ := (-249969/2097152:ℚ)

private def form_01100 : CornerBilinear := cornerBilinearOf 0 shift_01100 mixed_01100

private theorem check_01100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100) (cross:=mixed_01100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100) (ps:=profiles) box_01100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt17 pt28 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw129,pw129,pw129,pw94] (by decide +kernel) (gx:=gap16Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_01101 : RayRectangle := box_0110.half true true

private def pw143 := cornerPower qLo qHi (41956857/33554432:ℚ) (14250347482376,14250347482413) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (16791033/33554432:ℚ) (3337685406463,3337685406491) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (25152007/33554432:ℚ) (6332843541865,6332843541887) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw143,pw144,pw145,pw144]⟩

private def shift_01101 : Fin 3 → ℚ := ![(208121/4194304:ℚ), (490739/4194304:ℚ), (-3147773/4194304:ℚ)]

private def mixed_01101 : ℚ := (173691/2097152:ℚ)

private def form_01101 : CornerBilinear := cornerBilinearOf 0 shift_01101 mixed_01101

private theorem check_01101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101) (cross:=mixed_01101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101) (ps:=profiles) box_01101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt25 pt29 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw28,pw93,pw63,pw103] (by decide +kernel) (gx:=gap16Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_0110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_split box_0110 true check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half false true

private def pw146 := cornerPower qLo qHi (11454881/8388608:ℚ) (16385002297413,16385002297471) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (3066273/8388608:ℚ) (2028831812595,2028831812620) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (5322335/8388608:ℚ) (4862178682313,4862178682339) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw19,pw0,![pw146,pw147,pw148,pw147]⟩

private def gap18Cap : ℚ := 4*(pw31.cert.values.hi)

private theorem gap18 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_uniform pw31 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap19Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap19 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw149 := cornerPower (2-qHi) (2-qLo) (8/11:ℚ) (8761918193088,8761918193121) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw150 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0111 : Fin 3 → ℚ := ![(634365/16777216:ℚ), (785435/4194304:ℚ), (-12899457/16777216:ℚ)]

private def mixed_0111 : ℚ := (-226899/2097152:ℚ)

private def form_0111 : CornerBilinear := cornerBilinearOf 0 shift_0111 mixed_0111

private theorem check_0111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111) (cross:=mixed_0111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111) (ps:=profiles) box_0111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt30 pt27 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw149,pw103,pw17,pw150] (by decide +kernel) (gx:=gap18Cap) (gy:=gap19Cap)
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

private def pw153 := cornerPower qLo qHi (64790967/33554432:ℚ) (28374363479451,28374363479653) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (2317897/33554432:ℚ) (144678549821,144678549828) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw153,pw154,pw154,pw154]⟩

private def gap20Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap20 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw155 := cornerPower (2-qHi) (2-qLo) (16/31:ℚ) (7599480737076,7599480737133) (by decide +kernel)

private def pw156 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_1 : Fin 3 → ℚ := ![(-177415/4194304:ℚ), (927803/8388608:ℚ), (-1444429/2097152:ℚ)]

private def mixed_1 : ℚ := (-4049833/16777216:ℚ)

private def form_1 : CornerBilinear := cornerBilinearOf 0 shift_1 mixed_1

private theorem check_1 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1) (cross:=mixed_1)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1) (ps:=profiles) box_1 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt31 pt32 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw155,pw15,pw103,pw156] (by decide +kernel) (gx:=gap19Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_root : AdaptiveCornerCheck 0 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 8 → Fin 4 → ℚ := ![![(247/1980:ℚ), (689/1760:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(247/2000:ℚ), (6201/16000:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(1799/15840:ℚ), (689/1760:ℚ), (49/99:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (6201/16000:ℚ), (49/100:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)], ![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(7663/15840:ℚ), (689/1760:ℚ), (247/1980:ℚ)], ![(3964436539/8388608000:ℚ), (1655235399/4194304000:ℚ), (1113700663/8388608000:ℚ)], ![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)], ![(3973901749/8388608000:ℚ), (3393788019/8388608000:ℚ), (127614779/1048576000:ℚ)], ![(49/99:ℚ), (689/1760:ℚ), (1799/15840:ℚ)], ![(101588833/209715200:ℚ), (826028517/2097152000:ℚ), (255235153/2097152000:ℚ)], ![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)], ![(81284857/167772160:ℚ), (53064041/131072000:ℚ), (464133263/4194304000:ℚ)]]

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


end HlawkaExplicitHighZeroBox1001011Ray0
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    (let z : Fin 3 → ℝ := ![x, 1, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 10 → Fin 4 → ℚ := ![![(247/1980:ℚ), (421/990:ℚ), (9/20:ℚ), (0:ℚ)], ![(247/2000:ℚ), (421/1000:ℚ), (891/2000:ℚ), (1/100:ℚ)], ![(1/10:ℚ), (9/20:ℚ), (9/20:ℚ), (0:ℚ)], ![(99/1000:ℚ), (891/2000:ℚ), (891/2000:ℚ), (1/100:ℚ)], ![(247/1980:ℚ), (17/40:ℚ), (1783/3960:ℚ), (0:ℚ)], ![(247/2000:ℚ), (1683/4000:ℚ), (1783/4000:ℚ), (1/100:ℚ)], ![(367/3960:ℚ), (3593/7920:ℚ), (3593/7920:ℚ), (0:ℚ)], ![(367/4000:ℚ), (3593/8000:ℚ), (3593/8000:ℚ), (1/100:ℚ)], ![(367/3960:ℚ), (17/40:ℚ), (191/396:ℚ), (0:ℚ)], ![(367/4000:ℚ), (1683/4000:ℚ), (191/400:ℚ), (1/100:ℚ)]]
      let A : Fin 10 → Fin 3 → ℚ := ![![(9/20:ℚ), (421/990:ℚ), (247/1980:ℚ)], ![(3719587329/8388608000:ℚ), (1777070519/4194304000:ℚ), (1114879633/8388608000:ℚ)], ![(9/20:ℚ), (9/20:ℚ), (1/10:ℚ)], ![(1859797497/4194304000:ℚ), (3759655069/8388608000:ℚ), (909357937/8388608000:ℚ)], ![(1783/3960:ℚ), (17/40:ℚ), (247/1980:ℚ)], ![(465210407/1048576000:ℚ), (3552044981/8388608000:ℚ), (1114879763/8388608000:ℚ)], ![(3593/7920:ℚ), (3593/7920:ℚ), (367/3960:ℚ)], ![(1874924979/4194304000:ℚ), (3790215093/8388608000:ℚ), (848542949/8388608000:ℚ)], ![(191/396:ℚ), (17/40:ℚ), (367/3960:ℚ)], ![(398027719/838860800:ℚ), (3559694561/8388608000:ℚ), (848636249/8388608000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 10,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) ∧
    (let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 10 → Fin 4 → ℚ := ![![(367/3960:ℚ), (3593/7920:ℚ), (3593/7920:ℚ), (0:ℚ)], ![(367/4000:ℚ), (3593/8000:ℚ), (3593/8000:ℚ), (1/100:ℚ)], ![(367/3960:ℚ), (1181/2640:ℚ), (3643/7920:ℚ), (0:ℚ)], ![(367/4000:ℚ), (3543/8000:ℚ), (3643/8000:ℚ), (1/100:ℚ)], ![(607/7920:ℚ), (7313/15840:ℚ), (7313/15840:ℚ), (0:ℚ)], ![(607/8000:ℚ), (7313/16000:ℚ), (7313/16000:ℚ), (1/100:ℚ)], ![(59/660:ℚ), (1181/2640:ℚ), (1223/2640:ℚ), (0:ℚ)], ![(177/2000:ℚ), (3543/8000:ℚ), (3669/8000:ℚ), (1/100:ℚ)], ![(607/7920:ℚ), (911/1980:ℚ), (1223/2640:ℚ), (0:ℚ)], ![(607/8000:ℚ), (911/2000:ℚ), (3669/8000:ℚ), (1/100:ℚ)]]
      let A : Fin 10 → Fin 3 → ℚ := ![![(3593/7920:ℚ), (3593/7920:ℚ), (367/3960:ℚ)], ![(3760388803/8388608000:ℚ), (3776740193/8388608000:ℚ), (212869751/2097152000:ℚ)], ![(3643/7920:ℚ), (1181/2640:ℚ), (367/3960:ℚ)], ![(3810649263/8388608000:ℚ), (1863238109/4194304000:ℚ), (851482519/8388608000:ℚ)], ![(7313/15840:ℚ), (7313/15840:ℚ), (607/7920:ℚ)], ![(3825510609/8388608000:ℚ), (3844615349/8388608000:ℚ), (359241021/4194304000:ℚ)], ![(1223/2640:ℚ), (1181/2640:ℚ), (59/660:ℚ)], ![(3837909879/8388608000:ℚ), (3726473823/8388608000:ℚ), (412112149/4194304000:ℚ)], ![(1223/2640:ℚ), (911/1980:ℚ), (607/7920:ℚ)], ![(3838635829/8388608000:ℚ), (3831488159/8388608000:ℚ), (179621003/2097152000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 10,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) ∧
    (let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(247/1980:ℚ), (689/1760:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(247/2000:ℚ), (6201/16000:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(1799/15840:ℚ), (689/1760:ℚ), (49/99:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (6201/16000:ℚ), (49/100:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)], ![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(7663/15840:ℚ), (689/1760:ℚ), (247/1980:ℚ)], ![(3964436539/8388608000:ℚ), (1655235399/4194304000:ℚ), (1113700663/8388608000:ℚ)], ![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)], ![(3973901749/8388608000:ℚ), (3393788019/8388608000:ℚ), (127614779/1048576000:ℚ)], ![(49/99:ℚ), (689/1760:ℚ), (1799/15840:ℚ)], ![(101588833/209715200:ℚ), (826028517/2097152000:ℚ), (255235153/2097152000:ℚ)], ![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)], ![(81284857/167772160:ℚ), (53064041/131072000:ℚ), (464133263/4194304000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) := by
  intro x y hx hy
  refine ⟨?_,?_,?_⟩
  · obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox1011Ray1.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj
  · obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox10101010Ray0.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj
  · obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox1001011Ray0.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj

#print axioms solution

