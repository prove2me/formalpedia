-- Prove2me | solution 1 for Hlawka320.b0r56p60
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T12:28:21.569475+00:00
-- url     : https://prove2.me/submissions/1509375f-5145-43e2-99d6-0022402656d4

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

section
open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.DiagonalCutoff6
theorem total_eq (X : Fin 3 → Fin 3 → ℝ) : total X = X 0+X 1+X 2 := by
  simp [total,Fin.sum_univ_three]
end HlawkaSchatten.DiagonalCutoff6
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.MiddlePrimal
@[simp] theorem dot_unit (i : Fin 16) (z : Fin 16 → ℝ) : dotForm (unitForm i) z=z i := by
  simp only [dotForm,unitForm,apply_ite (fun r : ℚ => (r:ℝ)),Rat.cast_one,Rat.cast_zero,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]

@[simp] theorem dot_add (a b : FrameForm) (z : Fin 16 → ℝ) :
    dotForm (a+b) z=dotForm a z+dotForm b z := by
  simp only [dotForm,Pi.add_apply,Rat.cast_add,add_mul,Finset.sum_add_distrib]

@[simp] theorem dot_sub (a b : FrameForm) (z : Fin 16 → ℝ) :
    dotForm (a-b) z=dotForm a z-dotForm b z := by
  simp only [dotForm,Pi.sub_apply,Rat.cast_sub,sub_mul,Finset.sum_sub_distrib]

@[simp] theorem dot_neg (a : FrameForm) (z : Fin 16 → ℝ) : dotForm (-a) z= -dotForm a z := by
  simp only [dotForm,Pi.neg_apply,Rat.cast_neg,neg_mul,Finset.sum_neg_distrib]

@[simp] theorem dot_mul_const (k : ℚ) (a : FrameForm) (z : Fin 16 → ℝ) :
    dotForm (fun i => k*a i) z=(k:ℝ)*dotForm a z := by
  simp only [dotForm,Rat.cast_mul,Finset.mul_sum,mul_assoc]

@[simp] theorem dot_coord (p : ℝ) (X : Matrix3) (i j : Fin 3) :
    dotForm (coordForm i j) (chartPoint p X)=X i j := by
  rw [coordForm,dot_unit]
  fin_cases i <;> fin_cases j <;> rfl

@[simp] theorem dot_total (p : ℝ) (X : Matrix3) (j : Fin 3) :
    dotForm (totalForm j) (chartPoint p X)=total X j := by
  simp only [totalForm,dot_add,dot_coord,total_eq,Pi.add_apply]

@[simp] theorem dot_pairCoord (p : ℝ) (X : Matrix3) (i j : Fin 3) :
    dotForm (pairCoordForm i j) (chartPoint p X)=pair X i j := by
  simp only [pairCoordForm,dot_sub,dot_total,dot_coord,pair,Pi.sub_apply]

theorem positiveTailRanges {p k A d : ℝ} {X : Matrix3} {o : Fin 3 → Fin 3 → Fin 3}
    (hX : PositiveOrdered p k A d X o) {rho : ℚ} (h : SmallPairTails (rho:ℝ) X) :
    (tailRatioRanges rho).Contains X o (fun _ _ => true) := by
  intro i
  have hne (j : Fin 3) (hj : j≠0) : i≠o i j := by
    exact fun he => hj (((hX.1.permutation i).1 ((hX.2 i).trans he)).symm)
  have h₁ := h i (o i 1) (hne 1 (by decide))
  have h₂ := h i (o i 2) (hne 2 (by decide))
  have O := hX.1.ordered i
  simp only [tailRatioRanges,Rat.cast_zero,zero_mul,signedPair,signValue,if_true,one_mul,hX.2] at O ⊢
  exact ⟨O.1.trans O.2.1,h₁,O.1,h₂⟩
end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsRelative2061d640n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10113510555587, 10113510555590), (10227418114527, 10227418114530), (10341720995428, 10341720995431),
  (10456417536821, 10456417536824), (10571506096779, 10571506096782), (10686985052534, 10686985052537), (10802852800122, 10802852800125),
  (10919107754016, 10919107754019), (11035748346789, 11035748346792), (11152773028771, 11152773028774), (11270180267724, 11270180267727),
  (11387968548519, 11387968548522), (11506136372824, 11506136372827), (11624682258802, 11624682258805), (11743604740814, 11743604740817),
  (11862902369125, 11862902369128), (11982573709631, 11982573709634), (12102617343573, 12102617343576), (12223031867279, 12223031867282),
  (12343815891893, 12343815891896), (12464968043127, 12464968043130), (12586486961004, 12586486961007), (12708371299620, 12708371299623),
  (12830619726904, 12830619726907), (12953230924387, 12953230924390), (13076203586970, 13076203586973), (13199536422709, 13199536422712),
  (13323228152595, 13323228152598), (13447277510342, 13447277510345), (13571683242180, 13571683242183), (13696444106655, 13696444106658),
  (13821558874427, 13821558874430), (13947026328083, 13947026328086), (14072845261942, 14072845261945), (14199014481871, 14199014481874),
  (14325532805107, 14325532805110), (14452399060079, 14452399060082), (14579612086233, 14579612086236), (14707170733863, 14707170733866),
  (14835073863948, 14835073863951), (14963320347986, 14963320347989), (15091909067837, 15091909067840), (15220838915566, 15220838915569),
  (15350108793294, 15350108793297), (15479717613043, 15479717613046), (15609664296596, 15609664296599), (15739947775350, 15739947775353),
  (15870566990177, 15870566990180), (16001520891287, 16001520891290), (16132808438089, 16132808438092), (16264428599068, 16264428599071),
  (16396380351647, 16396380351650), (16528662682064, 16528662682067), (16661274585248, 16661274585251), (16794215064695, 16794215064698),
  (16927483132351, 16927483132354), (17061077808492, 17061077808495), (17194998121613, 17194998121616), (17329243108310, 17329243108313),
  (17463811813174, 17463811813177), (17598703288681, 17598703288684), (17733916595082, 17733916595085), (17869450800307, 17869450800310),
  (18005304979852, 18005304979855), (18141478216685, 18141478216688), (18277969601148, 18277969601151), (18414778230855, 18414778230858),
  (18551903210599, 18551903210602), (18689343652262, 18689343652265), (18827098674716, 18827098674719), (18965167403741, 18965167403744),
  (19103548971929, 19103548971932), (19242242518602, 19242242518605), (19381247189726, 19381247189729), (19520562137823, 19520562137826),
  (19660186521895, 19660186521898), (19800119507336, 19800119507339), (19940360265859, 19940360265862), (20080907975412, 20080907975415),
  (20221761820106, 20221761820109), (20362920990136, 20362920990139), (20504384681707, 20504384681710), (20646152096963, 20646152096966),
  (20788222443914, 20788222443917), (20930594936364, 20930594936367), (21073268793843, 21073268793846), (21216243241540, 21216243241543),
  (21359517510233, 21359517510236), (21503090836226, 21503090836229), (21646962461279, 21646962461282), (21791131632551, 21791131632554),
  (21935597602531, 21935597602534), (22080359628981, 22080359628984), (22225416974871, 22225416974874), (22370768908321, 22370768908324),
  (22516414702544, 22516414702547), (22662353635783, 22662353635786), (22808584991258, 22808584991261), (22955108057111, 22955108057114),
  (23101922126345, 23101922126348), (23249026496774, 23249026496777), (23396420470969, 23396420470972), (23544103356205, 23544103356208),
  (23692074464408, 23692074464411), (23840333112102, 23840333112105), (23988878620365, 23988878620368), (24137710314774, 24137710314777),
  (24286827525356, 24286827525359), (24436229586543, 24436229586546), (24585915837122, 24585915837125), (24735885620190, 24735885620193),
  (24886138283107, 24886138283110), (25036673177452, 25036673177455), (25187489658974, 25187489658977), (25338587087555, 25338587087558),
  (25489964827161, 25489964827164), (25641622245801, 25641622245804), (25793558715486, 25793558715489), (25945773612185, 25945773612188),
  (26098266315787, 26098266315790), (26251036210059, 26251036210062), (26404082682606, 26404082682609), (26557405124833, 26557405124836),
  (26711002931905, 26711002931908), (26864875502711, 26864875502714), (27019022239823, 27019022239826), (27173442549463, 27173442549466),
  (27328135841463, 27328135841466)
]

def supportGridRelative2061d640n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative2061d640n128[i.val]!⟩

theorem supportGridValidRelative2061d640n128 : supportGridRelative2061d640n128.Valid (2061/1421:ℚ) (2061/1421:ℚ) := by
  refine ⟨?_, by decide +kernel⟩
  intro i
  fin_cases i <;> decide +kernel


end HlawkaSchatten.MiddlePrimal

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000
set_option Elab.async false

namespace HlawkaSchatten.DiagonalCutoff4

private theorem middlePrimalMainLeNorm {p : ℝ} (hp : 1 ≤ p) (X : Matrix3)
    (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool) (i : Fin 3) :
    signedPair X signs i (orders i 0) ≤ lpNorm p (pair X i) := by
  calc
    _ ≤ |signedPair X signs i (orders i 0)| := le_abs_self _
    _ = |pair X i (orders i 0)| := abs_signedPair X signs i (orders i 0)
    _ ≤ lpNorm p (pair X i) := by
      simpa [Real.norm_eq_abs] using norm_apply_le_lpNorm hp (pair X i) (orders i 0)

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (103/32 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2402918277323/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (832532544203/5000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12402918277323/10000000000000 : ℝ) ^ (103/32 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12402918277323/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(103/32:ℚ)) ⟨12402918277323, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (14067983365729/10000000000000 : ℝ) ^ (103/32 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14067983365729/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(103/32:ℚ)) ⟨14067983365729, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (103/32 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(6023303/5150000:ℚ),(14773617/6437500:ℚ),(709413/1000000:ℚ),(2402918277323/10000000000000:ℚ),(832532544203/5000000000000:ℚ)⟩
private def cap_relativeHlawka320Band0BoxCap560600_0 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(66169/100000000:ℚ),(307891/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560600_0_valid : cap_relativeHlawka320Band0BoxCap560600_0.Valid (103/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560600_0) (p:=(103/32:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(6196537877/5000000000000:ℚ)⟩,⟨(665593099/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(665593099/5000000000000:ℚ),(6196537877/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560600_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(307891/100000000:ℚ),(307891/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560600_1_valid : cap_relativeHlawka320Band0BoxCap560600_1.Valid (103/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560600_1) (p:=(103/32:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(6196537877/5000000000000:ℚ)⟩,⟨(6196537877/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6196537877/5000000000000:ℚ),(6196537877/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560600_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(307891/100000000:ℚ),(66169/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560600_2_valid : cap_relativeHlawka320Band0BoxCap560600_2.Valid (103/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560600_2) (p:=(103/32:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(665593099/5000000000000:ℚ)⟩,⟨(6196537877/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6196537877/5000000000000:ℚ),(665593099/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560600_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9996978476793/10000000000000:ℚ),(153931/50000000:ℚ),(549613/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560600_3_valid : cap_relativeHlawka320Band0BoxCap560600_3.Valid (103/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560600_3) (p:=(103/32:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(665593099/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(6196537877/5000000000000:ℚ)⟩,⟨(6196537877/5000000000000:ℚ),(665593099/5000000000000:ℚ)⟩,⟨(6196537877/5000000000000:ℚ),(6196537877/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560600_4 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9996978476793/10000000000000:ℚ),(549613/100000000:ℚ),(153931/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560600_4_valid : cap_relativeHlawka320Band0BoxCap560600_4.Valid (103/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560600_4) (p:=(103/32:ℚ)) (caps:=![⟨(665593099/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(665593099/5000000000000:ℚ),(6196537877/5000000000000:ℚ)⟩,⟨(6196537877/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6196537877/5000000000000:ℚ),(6196537877/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560600_5 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(624811154699/625000000000:ℚ),(549613/100000000:ℚ),(33081/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560600_5_valid : cap_relativeHlawka320Band0BoxCap560600_5.Valid (103/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560600_5) (p:=(103/32:ℚ)) (caps:=![⟨(665593099/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(665593099/5000000000000:ℚ),(665593099/5000000000000:ℚ)⟩,⟨(6196537877/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6196537877/5000000000000:ℚ),(665593099/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560600_6 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9993957545543/10000000000000:ℚ),(274781/50000000:ℚ),(274781/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560600_6_valid : cap_relativeHlawka320Band0BoxCap560600_6.Valid (103/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560600_6) (p:=(103/32:ℚ)) (caps:=![⟨(665593099/5000000000000:ℚ),(665593099/5000000000000:ℚ)⟩,⟨(665593099/5000000000000:ℚ),(6196537877/5000000000000:ℚ)⟩,⟨(6196537877/5000000000000:ℚ),(665593099/5000000000000:ℚ)⟩,⟨(6196537877/5000000000000:ℚ),(6196537877/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560600_7 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1246499199603/1250000000000:ℚ),(76907/25000000:ℚ),(2548403/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560600_7_valid : cap_relativeHlawka320Band0BoxCap560600_7.Valid (103/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560600_7) (p:=(103/32:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(6196537877/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(28844260663/2500000000000:ℚ)⟩,⟨(6196537877/5000000000000:ℚ),(6196537877/5000000000000:ℚ)⟩,⟨(6196537877/5000000000000:ℚ),(28844260663/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560600_8 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(307891/100000000:ℚ),(1428147/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560600_8_valid : cap_relativeHlawka320Band0BoxCap560600_8.Valid (103/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560600_8) (p:=(103/32:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(28844260663/2500000000000:ℚ)⟩,⟨(6196537877/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6196537877/5000000000000:ℚ),(28844260663/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560600_9 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1246499199603/1250000000000:ℚ),(2548403/100000000:ℚ),(76907/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560600_9_valid : cap_relativeHlawka320Band0BoxCap560600_9.Valid (103/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560600_9) (p:=(103/32:ℚ)) (caps:=![⟨(6196537877/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6196537877/5000000000000:ℚ),(6196537877/5000000000000:ℚ)⟩,⟨(28844260663/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(28844260663/2500000000000:ℚ),(6196537877/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560600_10 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1428147/100000000:ℚ),(307891/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560600_10_valid : cap_relativeHlawka320Band0BoxCap560600_10.Valid (103/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560600_10) (p:=(103/32:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(6196537877/5000000000000:ℚ)⟩,⟨(28844260663/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(28844260663/2500000000000:ℚ),(6196537877/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560600_11 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1246499199603/1250000000000:ℚ),(2548403/100000000:ℚ),(285387/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560600_11_valid : cap_relativeHlawka320Band0BoxCap560600_11.Valid (103/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560600_11) (p:=(103/32:ℚ)) (caps:=![⟨(6196537877/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6196537877/5000000000000:ℚ),(28844260663/2500000000000:ℚ)⟩,⟨(28844260663/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(28844260663/2500000000000:ℚ),(28844260663/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560600_12 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1428147/100000000:ℚ),(1428147/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560600_12_valid : cap_relativeHlawka320Band0BoxCap560600_12.Valid (103/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560600_12) (p:=(103/32:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(28844260663/2500000000000:ℚ)⟩,⟨(28844260663/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(28844260663/2500000000000:ℚ),(28844260663/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560600_13 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1246499199603/1250000000000:ℚ),(285387/20000000:ℚ),(2548403/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560600_13_valid : cap_relativeHlawka320Band0BoxCap560600_13.Valid (103/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560600_13) (p:=(103/32:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(6196537877/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(28844260663/2500000000000:ℚ)⟩,⟨(28844260663/2500000000000:ℚ),(6196537877/5000000000000:ℚ)⟩,⟨(28844260663/2500000000000:ℚ),(28844260663/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band0BoxCap560600 : ChartReplay 128 96 14 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative2061d640n128 (by decide) (2061/1421:ℚ) 11662592353348501857027973150546138715763450938365277879711914035783092044460551137979050071163577294488171888034724763623101472804230744457292251739785809356830273746379790101941850898770675475245382548325486903151726799724342985821071335440390598048094092307586948333829671135204222663460097299803446064955508585219709104660205254490201062350282586341258584702921650322356992032590071277701761154421631795255915298230846223123620759531362946570141361007478318477145472115789622765797028961941510572209294944202960646652010924710963045842798595675199773234671667202747943280913289525338988927077017428149296853476577854568535238778522238194810056021058693926017902205863126103648225776129491544917796164890110519825715392826484335631773673704346646911095652305164826167787742794219569259913045512975861197983316552542015477349222744074784897839777566397333528826289285599026579083935380204289662848250566025129155439633878582260486829231540690831739990885423281894489423534011767740530209394624878075345532768218043728769052742150394012993239848692935612478750554963503899558987141359976397946034045137748827502780666354658330220304632029949662032192595793124403513981130641589406766169866449750558666135883536539105917593152139845745732263886407035682840659310615338124655232939135423549965955332672631260046812717142349588922309331510794255688378031607591390680228036126248284075566530223349571215186216484670915775981579340899815521322899852540254659212579653034037490980514997578027077748035502231448150908708363675429047204238411671449097903963180304361967540137802144558678475654961667152623465788214851266196697707493252834480821503095464508238173271599774102655542118125734886023491881297402584065584615429104463826842169595900898498165626323866962432512052481347769144650482283663236089490098764769402809170530721397679970204971747350785812544315138717822113975191066382341939513270837123253391041027429274808885788317971983352638293493816364199045405588452184035617549908241268538327784583294313783893203246651163282522276823597224213574219858357397095197843057208562112673710478585158980425381732516832554163057643232274209140032993136299044306653269973245544611704207021977994280934061506566145549969105696089884468889304731738753893845473490989495751273793735079349430673758527243720001364637126183055800235990365708508894613458767567028752066878653682482066157885057725409446463251006348012385795684233325523481997429278102143634506458154859151950798817483434384155761368 j.val
  caps := ![cap_relativeHlawka320Band0BoxCap560600_0,cap_relativeHlawka320Band0BoxCap560600_1,cap_relativeHlawka320Band0BoxCap560600_2,cap_relativeHlawka320Band0BoxCap560600_3,cap_relativeHlawka320Band0BoxCap560600_4,cap_relativeHlawka320Band0BoxCap560600_5,cap_relativeHlawka320Band0BoxCap560600_6,cap_relativeHlawka320Band0BoxCap560600_7,cap_relativeHlawka320Band0BoxCap560600_8,cap_relativeHlawka320Band0BoxCap560600_9,cap_relativeHlawka320Band0BoxCap560600_10,cap_relativeHlawka320Band0BoxCap560600_11,cap_relativeHlawka320Band0BoxCap560600_12,cap_relativeHlawka320Band0BoxCap560600_13]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0BoxCap560600_0 : ReplayLeaf 96 14 := (decodeReplayLeaf 16 3487860606298305789498935756290972378541762836995931318258449277402421902467607125596652292722855039817565969242034232146659288332213495798849704843505912768676144282248741411024538933527064621553727620587491276535751797519307866658079454546636929 (-5172149483840117659653/1287500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560600_1 : ReplayLeaf 96 14 := (decodeReplayLeaf 16 3487910616406552024600947418655349024372682509680273954799158933860089635619676062278216884695189123481163314119593331814110624102562354038590828468742165210728268980533187411481663050429830890918950619059901863253583610746938918088249443504980097 (-10344447034798470668403/2575000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560600_2 : ReplayLeaf 96 14 := (decodeReplayLeaf 16 3487984537597804153311746896595281276940460943558339224122108119130130030757330224143560988243047108669908754296521962641879918194289178088302401710145006634781866523622307333216237167085036538925887295103977410978024389936278480717907471775678724 (-5172333125174197815903/1287500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560600_3 : ReplayLeaf 96 14 := (decodeReplayLeaf 16 3487750427778575197359935828432838029430698342689340889809366763082672564730594506599448946401527761597319997634179791274012356738083794107139111519737704987663441983065642932492262331075161289770357137565678353548765738826468804536360760288989315 (-25859929862598201/6437500000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560600_4 : ReplayLeaf 96 14 := (decodeReplayLeaf 16 3487968180124898863628149603574232907908439524762398716706692591845829331422931791252473303961799064695475552272420203222261562897849475880123160907885099353825237923405307821387839012263436206222966401985325622778341142714952230768760784564109574 (-646538617525851835077/160937500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560600_5 : ReplayLeaf 96 14 := (decodeReplayLeaf 16 3487774859800207776382833908842894954587460430678304106538118826642498580502157216161715985237874737145929538126498125648962396665448429798922129368966148442487611827024531832636779610608799261495865445483765385787817340019395715817660082124718211 (-2586011083955836178919/643750000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560600_6 : ReplayLeaf 96 14 := (decodeReplayLeaf 16 3487976931893841646155667603944582887048200820393675178527797197147145884745079249831253535410659906753800673834075268435086559540407898937742717411113798492139943056608753789664689311224535903401337021053109666364476454551063666954380475110113542 (-1293080463741048719529/321875000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560600_7 : ReplayLeaf 96 14 := (decodeReplayLeaf 16 3487800620215341276126359273575544913047100872136063852246587480480234521685714398052165423517935816690517936645497740617578790879588812814890139540315411530672591112436695102295778188987100438434708492359274320077954930855816041343937863525376131 (-1034412074547978317931/257500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560600_8 : ReplayLeaf 96 14 := (decodeReplayLeaf 16 3488064163067027807316765198714378845168082411950720783709629544541315716963088127159543210518998537079079116570212892818015330886269120557077861726870210965516053455775698934499671084554843037763258368379648408733972748946019841320296461502103814 (-5172451177495567641579/1287500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560600_9 : ReplayLeaf 96 14 := (decodeReplayLeaf 16 3480909904519175810605956424185800300295835282594913881017921976859104109400994365549432237303155543910469844813534461218713482996662606293672410473189764715531571716201214880033769556625463691035343765937732800446653759686301011613322730306912513 (-10323684381343879586169/2575000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560600_10 : ReplayLeaf 96 14 := (decodeReplayLeaf 16 3483619384461954787165177145796635025287788420030460629218899093722700426877659978774629262678129723115902634382978882724800169282093051451626996846517627335595980233260197599863648945556657823506114957621896160017202467719184131438249142668345601 (-5165860094111821380903/1287500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560600_11 : ReplayLeaf 96 14 := (decodeReplayLeaf 16 3487436119457631286997947799742856854809226536589813852151594070915482564155012605764161323176630852641410544071217672308991512960644441704098551727931246452985538840146503310749990547162347796588709300587219747062112846415465970510180322617970816 (-10343039903255536035903/2575000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560600_12 : ReplayLeaf 96 14 := (decodeReplayLeaf 16 3481419460637731709065275531422302950112260112757924531703007508804325570535117302032393751030635348325315133879061785382788743867611759300207914054851098638014483983386088633476273551417782648898502409301856539295250440000733627672012946489852169 (-10325195743454577375903/2575000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560600_13 : ReplayLeaf 96 14 := (decodeReplayLeaf 16 3487308515540808315455282870346333172279563573428775478352367844364989930379611994070638853102574964776690505376250683175743343186393268836230995687381671286272965566737976784777683151836254476758744832821323337394819499705910354626941690615283978 (-5171330794206048036939/1287500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560600_14 : ReplayLeaf 96 14 := (decodeReplayLeaf 16 3487463390594784450875214399472433737545955174072546845678381612008426182125249327309799271444257428155069375754047287379900368499425631680609429657565913875591261696028546747155308608041395053358675253311598903067392760124087656188428982199894282 (-10343120704200857678403/2575000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560600_15 : ReplayLeaf 96 14 := (decodeReplayLeaf 16 3487073650360569270437772796153630194920819612610158202036479478794576072040034970034268436621832644900211592973305403629978037525255486418720727136709041515452334555628147201808893177377860591257925217205910200861724135377753028998805921880649858 (-5170982566413201074439/1287500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560600_16 : ReplayLeaf 96 14 := (decodeReplayLeaf 16 3480795897100532104773567539319655881279314215508820337379480074925700810725682671169753051606938003987725065654031054194259645328377315829227814981643212105986120461907809575643966128642475835507261693884322709855397894567296134447531178530586754 (-2580836552323802686143/643750000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560600_17 : ReplayLeaf 96 14 := (decodeReplayLeaf 16 3482311385708924131582106711103164634822706685668306300528555927305727651572307597857930424280878043510685285592459899801442143064911615433520005138562371967877692004498200309722463686541106229349849458542130326353853464072021597418521339093573762 (-1032784096813404411/257500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560600_18 : ReplayLeaf 96 14 := (decodeReplayLeaf 16 3481563500168254784807220288165810439445602756916769941775782032686235845902186734290003513710117704936804176336362579138714397772621590379053020785360565192092460220329332912418460333567867263618372382576577217822893577251312113482399754048282754 (-413024921865717644919/103000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band0BoxCap560600 : ChartTree 96 14 :=
  .split 0 true
    (.split 1 false
      (.split 2 false
        (.split 0 false
          (.split 2 true
            (.split 1 true
              (.split 0 false
                (.split 2 true
                  (.leaf leaf_relativeHlawka320Band0BoxCap560600_0)
                  (.leaf leaf_relativeHlawka320Band0BoxCap560600_1))
                (.split 1 false
                  (.split 2 false
                    (.leaf leaf_relativeHlawka320Band0BoxCap560600_2)
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560600_3)
                      (.leaf leaf_relativeHlawka320Band0BoxCap560600_4)))
                  (.split 2 false
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560600_5)
                      (.leaf leaf_relativeHlawka320Band0BoxCap560600_6))
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560600_7)
                      (.leaf leaf_relativeHlawka320Band0BoxCap560600_8)))))
              (.leaf leaf_relativeHlawka320Band0BoxCap560600_9))
            (.leaf leaf_relativeHlawka320Band0BoxCap560600_10))
          (.split 1 true
            (.leaf leaf_relativeHlawka320Band0BoxCap560600_11)
            (.leaf leaf_relativeHlawka320Band0BoxCap560600_12)))
        (.leaf leaf_relativeHlawka320Band0BoxCap560600_13))
      (.leaf leaf_relativeHlawka320Band0BoxCap560600_14))
    (.split 1 true
      (.split 2 false
        (.split 1 false
          (.leaf leaf_relativeHlawka320Band0BoxCap560600_15)
          (.leaf leaf_relativeHlawka320Band0BoxCap560600_16))
        (.leaf leaf_relativeHlawka320Band0BoxCap560600_17))
      (.leaf leaf_relativeHlawka320Band0BoxCap560600_18))

private def supportIndex_relativeHlawka320Band0BoxCap560600 {n : ℕ} (start : ℕ) (h : start+n≤96)
    (j : Fin n) : Fin 96 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band0BoxCap560600_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560600.support (supportIndex_relativeHlawka320Band0BoxCap560600 0 (by decide) j)).witness).Valid supportGridRelative2061d640n128 (2061/1421:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560600_through96 : ∀ j : Fin 32, ((model_relativeHlawka320Band0BoxCap560600.support (supportIndex_relativeHlawka320Band0BoxCap560600 64 (by decide) j)).witness).Valid supportGridRelative2061d640n128 (2061/1421:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560600 : ∀ j, ((model_relativeHlawka320Band0BoxCap560600.support j).witness).Valid supportGridRelative2061d640n128 (2061/1421:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560600 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560600_through64 a
    rwa [hEq] at hValid
  by_cases ht96 : j.val<96
  · let a : Fin 32 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560600 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560600_through96 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band0BoxCap560600_0_valid : leaf_relativeHlawka320Band0BoxCap560600_0.Valid model_relativeHlawka320Band0BoxCap560600 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560600) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560600_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560600_1_valid : leaf_relativeHlawka320Band0BoxCap560600_1.Valid model_relativeHlawka320Band0BoxCap560600 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560600) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560600_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560600_2_valid : leaf_relativeHlawka320Band0BoxCap560600_2.Valid model_relativeHlawka320Band0BoxCap560600 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560600) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560600_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560600_3_valid : leaf_relativeHlawka320Band0BoxCap560600_3.Valid model_relativeHlawka320Band0BoxCap560600 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560600) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560600_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560600_4_valid : leaf_relativeHlawka320Band0BoxCap560600_4.Valid model_relativeHlawka320Band0BoxCap560600 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560600) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560600_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560600_5_valid : leaf_relativeHlawka320Band0BoxCap560600_5.Valid model_relativeHlawka320Band0BoxCap560600 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560600) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560600_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560600_6_valid : leaf_relativeHlawka320Band0BoxCap560600_6.Valid model_relativeHlawka320Band0BoxCap560600 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560600) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560600_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560600_7_valid : leaf_relativeHlawka320Band0BoxCap560600_7.Valid model_relativeHlawka320Band0BoxCap560600 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560600) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560600_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560600_8_valid : leaf_relativeHlawka320Band0BoxCap560600_8.Valid model_relativeHlawka320Band0BoxCap560600 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560600) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560600_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560600_9_valid : leaf_relativeHlawka320Band0BoxCap560600_9.Valid model_relativeHlawka320Band0BoxCap560600 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560600) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560600_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560600_10_valid : leaf_relativeHlawka320Band0BoxCap560600_10.Valid model_relativeHlawka320Band0BoxCap560600 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560600) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560600_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560600_11_valid : leaf_relativeHlawka320Band0BoxCap560600_11.Valid model_relativeHlawka320Band0BoxCap560600 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560600) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560600_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560600_12_valid : leaf_relativeHlawka320Band0BoxCap560600_12.Valid model_relativeHlawka320Band0BoxCap560600 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560600) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560600_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560600_13_valid : leaf_relativeHlawka320Band0BoxCap560600_13.Valid model_relativeHlawka320Band0BoxCap560600 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560600) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560600_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560600_14_valid : leaf_relativeHlawka320Band0BoxCap560600_14.Valid model_relativeHlawka320Band0BoxCap560600 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560600) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560600_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560600_15_valid : leaf_relativeHlawka320Band0BoxCap560600_15.Valid model_relativeHlawka320Band0BoxCap560600 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560600) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka320Band0BoxCap560600_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560600_16_valid : leaf_relativeHlawka320Band0BoxCap560600_16.Valid model_relativeHlawka320Band0BoxCap560600 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560600) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560600_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560600_17_valid : leaf_relativeHlawka320Band0BoxCap560600_17.Valid model_relativeHlawka320Band0BoxCap560600 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560600) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560600_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560600_18_valid : leaf_relativeHlawka320Band0BoxCap560600_18.Valid model_relativeHlawka320Band0BoxCap560600 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560600) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560600_18 (by decide +kernel)

private theorem valid_relativeHlawka320Band0BoxCap560600 : tree_relativeHlawka320Band0BoxCap560600.Valid model_relativeHlawka320Band0BoxCap560600 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560600_0_valid,leaf_relativeHlawka320Band0BoxCap560600_1_valid⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560600_2_valid,⟨leaf_relativeHlawka320Band0BoxCap560600_3_valid,leaf_relativeHlawka320Band0BoxCap560600_4_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560600_5_valid,leaf_relativeHlawka320Band0BoxCap560600_6_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560600_7_valid,leaf_relativeHlawka320Band0BoxCap560600_8_valid⟩⟩⟩⟩,leaf_relativeHlawka320Band0BoxCap560600_9_valid⟩,leaf_relativeHlawka320Band0BoxCap560600_10_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560600_11_valid,leaf_relativeHlawka320Band0BoxCap560600_12_valid⟩⟩,leaf_relativeHlawka320Band0BoxCap560600_13_valid⟩,leaf_relativeHlawka320Band0BoxCap560600_14_valid⟩,⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560600_15_valid,leaf_relativeHlawka320Band0BoxCap560600_16_valid⟩,leaf_relativeHlawka320Band0BoxCap560600_17_valid⟩,leaf_relativeHlawka320Band0BoxCap560600_18_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band0BoxCap560600 (p : ℝ) (hpa : (103/32 : ℝ)≤p) (hpb : p≤(2061/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (6023303/5150000 : ℝ) (14773617/6437500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0BoxCap560600.orders model_relativeHlawka320Band0BoxCap560600.signs := by
    simpa only [model_relativeHlawka320Band0BoxCap560600,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0BoxCap560600.orders model_relativeHlawka320Band0BoxCap560600.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0BoxCap560600.orders model_relativeHlawka320Band0BoxCap560600.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0BoxCap560600.caps j).Valid (103/32 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0BoxCap560600_0_valid
    · exact cap_relativeHlawka320Band0BoxCap560600_1_valid
    · exact cap_relativeHlawka320Band0BoxCap560600_2_valid
    · exact cap_relativeHlawka320Band0BoxCap560600_3_valid
    · exact cap_relativeHlawka320Band0BoxCap560600_4_valid
    · exact cap_relativeHlawka320Band0BoxCap560600_5_valid
    · exact cap_relativeHlawka320Band0BoxCap560600_6_valid
    · exact cap_relativeHlawka320Band0BoxCap560600_7_valid
    · exact cap_relativeHlawka320Band0BoxCap560600_8_valid
    · exact cap_relativeHlawka320Band0BoxCap560600_9_valid
    · exact cap_relativeHlawka320Band0BoxCap560600_10_valid
    · exact cap_relativeHlawka320Band0BoxCap560600_11_valid
    · exact cap_relativeHlawka320Band0BoxCap560600_12_valid
    · exact cap_relativeHlawka320Band0BoxCap560600_13_valid
  have hExtra : model_relativeHlawka320Band0BoxCap560600.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0BoxCap560600.extra.bound := by
    simp only [model_relativeHlawka320Band0BoxCap560600,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0BoxCap560600.signs i (model_relativeHlawka320Band0BoxCap560600.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0BoxCap560600 p (103/32 : ℝ) (2061/640:ℚ) (2061/1421:ℚ) supportGridRelative2061d640n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative2061d640n128,support_relativeHlawka320Band0BoxCap560600,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0BoxCap560600 valid_relativeHlawka320Band0BoxCap560600
private def model_relativeHlawka320Band0BoxCap560601 : ChartReplay 128 167 11 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative2061d640n128 (by decide) (2061/1421:ℚ) 638100318205125781731170857409802631084405337848034916096511595142209576995731100434468984223379080827128768988501823732399699263474881440386548260470549403791485014076288131258734829930420203727797877708514266072515747595592439923002891144513129089969311309661401894237613010764712135639401530121050380597240062701287286097681788548642830071324778211697500987008464757107289067304032261044966935839556092482579096552668737963655524471357486353077766414804926067368466516393427227742137358265541223966402578360031655891166156387133261216874189737089069679076630007286794118470609438786647765258518493631359566697377353561244222342663913346222871101695948925540683287773160759491568241814524776905209588386437502844572986343946288683088936582767086448004622497585017878862973816269258406632991356859127422398740184957383543991673892369091465633568156621221940631554355771398890748551972715214995096388584204086004069292799265891721468584550987962925565512419630067150407568756427707451973979273076208408468191689363409724713478532189505038518410289293670636638520564992147561823765491741431448637984622503341409072739376243758805823380241068717406319964199689182613573373298859863206142439716032643979541019435802733603086454743334696596467757979813232505807724910537540317770335024610227819609206117373513022643383839290103550675313208374655594985104314607232346685609356971775283823049695160979213846579320133360416573088635521559156920191616841207627000732259233449130439758665272038415154185972992814318239114637941309717498618661991695402955771218591821530348216321218310695149702758506417293104980111210450805643010283101241575881420698705169202307933746482772507401809695768606745858541309947247810654737246369131036232112117291059536442229388615649192861925390975983235397145646979375608557974116754961939986964538214779858521937410896613608072632836649797781656982934071966520970529172487509264075077135458754625246457093970820953146915324424836374906381173775435792378372595330319132372189466916956137524212035951402117739787332398872314141473767017067099738094812803920521586321555606875351996137537500302365471520180355686087687610456192027996898350993644498600518598155791434596136475182800766168989376154354527173310206922614038519084002027500643691641555046638757696925694362521052463145126007264379834085394692408358297768888793517465278187966302862817944219309905039197222082415349410037660457887330886061653767255448608580286218896586830282705865522564635655713571114321530001505731227611635969054708777888309861460024462702928886629111140267111984075408901375437321938805060828594807054159575218306722433726138563064316916031466576143101085326253872321994415219307326450283615318617923302427854608960709524814801502845344353934847623936544661282759006896863241091489334922375837186231506106905429932463948647982228857937646676866719729243244628955258762710082317700431793583480188869182424654310469169512831877840703965460874529777736796540338442721331570869131169416801045326248149592545873580362150580203479174276731050994517263583401428964745120642216154074431778450590639804835280548781494030480048325013168114412492759146563771232563987185363400484409226702101049625797633079256028440179828777795820096087621744570547838210419570509206428553327550083816354938658069773620858832028923063496712682211902668355672796305048453240594674376053997175226867241740594662905955004252224759025135777976522331594055122388053160235942574486232063396762317394126120796180508165470147060178833082768032338892788726323460590839924825178591590188456675341397711318686324823278187116047004700642602871029763950150366689904937584082570078669077432098141685450873544141613494289450837440950925005746033099937753871217845844214224788295005373230026978327362992198715340112601284672732484963788109539053965084563743819633059096796712563028635754814863065741018892414039532551211363642726027590811025629590109092654780088376760328128375837551444298773532484685091958974969663043148633873276437173880241225276792558184457739526589518572743058494118944160148801581320503967460028377205158215434400154287664045723112620182960489364747667345201349456109605723305500836900772226865078879027489092147614395648118576256239761060158072662795958441867945492240348205282788012757663030082158278632084200315047467729056454007171857041 j.val
  caps := ![cap_relativeHlawka320Band0BoxCap560600_0,cap_relativeHlawka320Band0BoxCap560600_1,cap_relativeHlawka320Band0BoxCap560600_4,cap_relativeHlawka320Band0BoxCap560600_5,cap_relativeHlawka320Band0BoxCap560600_6,cap_relativeHlawka320Band0BoxCap560600_7,cap_relativeHlawka320Band0BoxCap560600_9,cap_relativeHlawka320Band0BoxCap560600_10,cap_relativeHlawka320Band0BoxCap560600_11,cap_relativeHlawka320Band0BoxCap560600_12,cap_relativeHlawka320Band0BoxCap560600_13]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0BoxCap560601_0 : ReplayLeaf 167 11 := (decodeReplayLeaf 16 3487901630215226686724422752157761073876872939103441166736906477511174791775980108457746134376176847158794639743436118500997058570487861481629144414232505371012199158439332307135228177080329944592517235393529669473892728183511756310725763135230081 (-5172210180304863387153/1287500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560601_1 : ReplayLeaf 167 11 := (decodeReplayLeaf 16 3487843493464389639689974389530902371907304292201107478949941671843458177166548648327960033402678166755885629857767923272583273438567352707991456407948008326585039814751400979761620477372584138665494271827340702705167896778153377537494738848186497 (-10344248078901454521597/2575000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560601_2 : ReplayLeaf 167 11 := (decodeReplayLeaf 16 3487979458446185051542855740823064635717032389441367830720791763681920028373359916519184439155919750288006549436626363701712027545400789152520007627034294428958153468112196331415497854082149092001358598743907618768510799330115451108546453679825025 (-5172325597379525459991/1287500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560601_3 : ReplayLeaf 167 11 := (decodeReplayLeaf 16 3488017148355890031501503726582591759418425125420694320349794477615225261629665305657441460120938224792493095754130071753595546939207215371497936766038792309527009472413960944184655423333067725380353655687995043409356916078880483817743138442297602 (-10344763083800780609079/2575000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560601_4 : ReplayLeaf 167 11 := (decodeReplayLeaf 16 3487818045612432879738996993519692177572579963750094462587524023209265329367400846489994928364084691407062994959553535808422789593419459865294153827821444747246070176722357284462392921739432142784465882804625613679006723713854876928804201489232003 (-1293021567291534193269/321875000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560601_5 : ReplayLeaf 167 11 := (decodeReplayLeaf 16 3487972868572546877473186247269995733703373842184717096602323445705803382412891573724059761393322302224300594887498576883301178331425404639041081632082115180633184207390437699768386659830397648060241626798069790929340178040664633865490729978675460 (-10344631849507588527171/2575000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560601_6 : ReplayLeaf 167 11 := (decodeReplayLeaf 16 3487864435197218401520490287600919006066787666200103713019635820200324332610154118221541330169395584481395936511687249338498324279144574756740312808744392883952047903456785034560079307135834824216318062033116894241905623338067928793476428870307971 (-2068862060120154429411/515000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560601_7 : ReplayLeaf 167 11 := (decodeReplayLeaf 16 3488054577796280886388844960262609973877761089225901965403424910727978526725673398930083878587305039718563447075420668246720571828887462473611458050003089311377690204367987698084796328870058921159268332893912336867300507977715960986733840203104516 (-10344873867384640262811/2575000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560601_8 : ReplayLeaf 167 11 := (decodeReplayLeaf 16 3487737326172091541192330387896757050749473484021603489175343716764341196031089347898014587859144784433815865037816327539946456250931355498971450605251379247278932919956756376701875129120518086627662617603220152057530966999662960907932491285106819 (-10343933260905256513617/2575000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560601_9 : ReplayLeaf 167 11 := (decodeReplayLeaf 16 3487895144529313480002824041261762019415033427473957533604650408287791549782141373407958259659820817730075592822245492747712368524376321262510105984596047824457228095451826313910316391206926636621503453062876525427243639572618618897411287465873539 (-2586100305264023537163/643750000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560601_10 : ReplayLeaf 167 11 := (decodeReplayLeaf 16 3487837997561869269626049730238876638715156459961476682972695308042056243418621484335544762550553563641786204333554587962541490806935288839785197335527383432151595479026052480096325294780169249308876694970869608786282456141122539383809640953475203 (-5172115791915721281579/1287500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560601_11 : ReplayLeaf 167 11 := (decodeReplayLeaf 16 3487866857561836299010758662252690616230175687664593530776185208567162372426761118240224702909704113187834390551987592393302939285155148459602209413294598072260532922728380589957642888076854357088477260074260911993333761069478026511899841381646596 (-2586079277282630264811/643750000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560601_12 : ReplayLeaf 167 11 := (decodeReplayLeaf 16 3487983000828852963765260722830654881237172047690767003393009995589838226163398686784682611388893167279251016918362200156756582635433939488047492251832693797358083667176361526758984944672333657303415795948372947554895181219427635525207715658449156 (-1034466207943493722431/257500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560601_13 : ReplayLeaf 167 11 := (decodeReplayLeaf 16 3487923353355996019192672021165028834731811426427339101009417458737717058994174688438906179902284973945413668580106002974698651739001574124498801061467989290977230266016585066161020752268559150613479198086306656168678771002296070788444699549614340 (-10344485021397267098487/2575000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560601_14 : ReplayLeaf 167 11 := (decodeReplayLeaf 16 3483133791520266283352628170762534246801046611690387547436920228103450585493774856422689350714560500766078832075368107142637874096174859199554107222707000477796998213319835117350404613454112159347901288992728783263303922616428426787670390773235969 (-10330280066730174558831/2575000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560601_15 : ReplayLeaf 167 11 := (decodeReplayLeaf 16 3487151921389361341428256159227760191959630713072019405588269648171194783836084886440210077874979373166901239705139938481779000180566032582267001968904465879983388856985738211959071596061123976276468116946468316947147490732881530615701491967181057 (-10342197026641095471597/2575000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560601_16 : ReplayLeaf 167 11 := (decodeReplayLeaf 16 3482785335672286030904938374062153437331086555001167167828523017682572320076164375856454329696991076287055744034810588880684139468823221994271316124447084028411292413104486036141253475416555477335285008423684750586338514324733995903286767249899777 (-2582311597133466911661/643750000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560601_17 : ReplayLeaf 167 11 := (decodeReplayLeaf 16 3487302368465002803839501289907388850282118293152108005220464545163162528859630075423075250134123011475366120931595261315892155885655168465766211248872282635672285314431312443329683390323102846655021063539729437274015527387759530805893171809939584 (-413705728019980666419/103000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560601_18 : ReplayLeaf 167 11 := (decodeReplayLeaf 16 3486229755830838526536038891901943586742923049048762559782635417080898548323239685382417015741885345415790595916292940262751531458317699454107113465316424669540862783110987120489625393203696826567007175705366897902181171563523825681902378698805376 (-1033946211124963677/257500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560601_19 : ReplayLeaf 167 11 := (decodeReplayLeaf 16 3484588226121506834571090984576173852306793151025910766241597656106709705034179237012795338947692771564796836812299043321886060930189209144968083072290878477686607131172563831531004096357848108394669613072556068195743073546876248006617903772483712 (-10334593763930286452547/2575000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560601_20 : ReplayLeaf 167 11 := (decodeReplayLeaf 16 3487474408446757328856872451408458348958009959162128459524987449806163987581401645196690106961563469664821362692754789767280246402315485864654799476696071042740814393722222883038597282421095940597051158631142257888969809115950949372902148001087745 (-5171576678254032685689/1287500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560601_21 : ReplayLeaf 167 11 := (decodeReplayLeaf 16 3487155411678165756925451074449227265796151969421739059950287356085129107585134539691479731217315615890498058857341521561188796320266498265309743864022483560186644652880799565711856647400005522913441736632681646242678485334235352728295203188359430 (-10342207242017816781597/2575000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560601_22 : ReplayLeaf 167 11 := (decodeReplayLeaf 16 3488055437345016423132822931730021095317003258687173544492779574981329764509952933346761319206459967812880410758215443403200110461919752568939013683545212506663687612885023518777827486861105652118817776015133817733623633133862432576297678393688327 (-413795063787106952619/103000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560601_23 : ReplayLeaf 167 11 := (decodeReplayLeaf 16 3487377696190549051059605666914268270415102863176862036562171209130556028309051208307525529672554438683171874162476819324846765514694178457954483497572543192028016722680855373322103766849082653979101409660183030395598917419346184809499371887300738 (-5171433268648836179439/1287500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560601_24 : ReplayLeaf 167 11 := (decodeReplayLeaf 16 3485992155722804551381570581740485162202980523053559561547300512720526485516438653410445066455664512535617387356671859681780422157337169224096514313419392032753288545686134237008522749537100178752096846829015127372974737793213551260549175922450562 (-10338757199025272927547/2575000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560601_25 : ReplayLeaf 167 11 := (decodeReplayLeaf 16 3484894095236683972851686217671294614078909772673890916625325520034182543634215597712895769918048193006586762908718572350387529272812147416188882564617777439698671010632023390916184162277984370984427505607156453431224351119045938993065584508240002 (-10335500704311645105741/2575000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560601_26 : ReplayLeaf 167 11 := (decodeReplayLeaf 16 3481403806431973631231425662477545947721616164179014290591004190172854172196803425210761990335484874581845544872591086039533830969150903539552855413000614511350289747038660539296139131398044237171669217900353595245879708549402873072552443544141954 (-10325149209965688483831/2575000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band0BoxCap560601 : ChartTree 167 11 :=
  .split 0 true
    (.split 2 true
      (.split 1 false
        (.split 0 false
          (.split 2 false
            (.split 1 true
              (.split 0 false
                (.split 2 false
                  (.leaf leaf_relativeHlawka320Band0BoxCap560601_0)
                  (.split 1 false
                    (.leaf leaf_relativeHlawka320Band0BoxCap560601_1)
                    (.leaf leaf_relativeHlawka320Band0BoxCap560601_2)))
                (.split 2 false
                  (.split 1 false
                    (.leaf leaf_relativeHlawka320Band0BoxCap560601_3)
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560601_4)
                      (.leaf leaf_relativeHlawka320Band0BoxCap560601_5)))
                  (.split 1 false
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560601_6)
                      (.leaf leaf_relativeHlawka320Band0BoxCap560601_7))
                    (.split 0 true
                      (.split 1 true
                        (.leaf leaf_relativeHlawka320Band0BoxCap560601_8)
                        (.split 2 true
                          (.leaf leaf_relativeHlawka320Band0BoxCap560601_9)
                          (.leaf leaf_relativeHlawka320Band0BoxCap560601_10)))
                      (.split 1 true
                        (.leaf leaf_relativeHlawka320Band0BoxCap560601_11)
                        (.split 2 true
                          (.leaf leaf_relativeHlawka320Band0BoxCap560601_12)
                          (.leaf leaf_relativeHlawka320Band0BoxCap560601_13)))))))
              (.leaf leaf_relativeHlawka320Band0BoxCap560601_14))
            (.split 1 true
              (.leaf leaf_relativeHlawka320Band0BoxCap560601_15)
              (.leaf leaf_relativeHlawka320Band0BoxCap560601_16)))
          (.split 1 true
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band0BoxCap560601_17)
              (.leaf leaf_relativeHlawka320Band0BoxCap560601_18))
            (.leaf leaf_relativeHlawka320Band0BoxCap560601_19)))
        (.split 0 false
          (.leaf leaf_relativeHlawka320Band0BoxCap560601_20)
          (.leaf leaf_relativeHlawka320Band0BoxCap560601_21)))
      (.leaf leaf_relativeHlawka320Band0BoxCap560601_22))
    (.split 2 true
      (.split 1 true
        (.split 2 false
          (.leaf leaf_relativeHlawka320Band0BoxCap560601_23)
          (.leaf leaf_relativeHlawka320Band0BoxCap560601_24))
        (.leaf leaf_relativeHlawka320Band0BoxCap560601_25))
      (.leaf leaf_relativeHlawka320Band0BoxCap560601_26))

private def supportIndex_relativeHlawka320Band0BoxCap560601 {n : ℕ} (start : ℕ) (h : start+n≤167)
    (j : Fin n) : Fin 167 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band0BoxCap560601_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560601.support (supportIndex_relativeHlawka320Band0BoxCap560601 0 (by decide) j)).witness).Valid supportGridRelative2061d640n128 (2061/1421:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560601_through128 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560601.support (supportIndex_relativeHlawka320Band0BoxCap560601 64 (by decide) j)).witness).Valid supportGridRelative2061d640n128 (2061/1421:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560601_through167 : ∀ j : Fin 39, ((model_relativeHlawka320Band0BoxCap560601.support (supportIndex_relativeHlawka320Band0BoxCap560601 128 (by decide) j)).witness).Valid supportGridRelative2061d640n128 (2061/1421:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560601 : ∀ j, ((model_relativeHlawka320Band0BoxCap560601.support j).witness).Valid supportGridRelative2061d640n128 (2061/1421:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560601 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560601_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560601 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560601_through128 a
    rwa [hEq] at hValid
  by_cases ht167 : j.val<167
  · let a : Fin 39 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560601 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560601_through167 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band0BoxCap560601_0_valid : leaf_relativeHlawka320Band0BoxCap560601_0.Valid model_relativeHlawka320Band0BoxCap560601 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560601) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560601_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560601_1_valid : leaf_relativeHlawka320Band0BoxCap560601_1.Valid model_relativeHlawka320Band0BoxCap560601 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560601) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka320Band0BoxCap560601_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560601_2_valid : leaf_relativeHlawka320Band0BoxCap560601_2.Valid model_relativeHlawka320Band0BoxCap560601 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560601) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560601_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560601_3_valid : leaf_relativeHlawka320Band0BoxCap560601_3.Valid model_relativeHlawka320Band0BoxCap560601 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560601) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka320Band0BoxCap560601_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560601_4_valid : leaf_relativeHlawka320Band0BoxCap560601_4.Valid model_relativeHlawka320Band0BoxCap560601 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560601) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560601_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560601_5_valid : leaf_relativeHlawka320Band0BoxCap560601_5.Valid model_relativeHlawka320Band0BoxCap560601 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560601) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560601_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560601_6_valid : leaf_relativeHlawka320Band0BoxCap560601_6.Valid model_relativeHlawka320Band0BoxCap560601 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560601) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560601_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560601_7_valid : leaf_relativeHlawka320Band0BoxCap560601_7.Valid model_relativeHlawka320Band0BoxCap560601 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560601) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560601_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560601_8_valid : leaf_relativeHlawka320Band0BoxCap560601_8.Valid model_relativeHlawka320Band0BoxCap560601 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560601) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560601_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560601_9_valid : leaf_relativeHlawka320Band0BoxCap560601_9.Valid model_relativeHlawka320Band0BoxCap560601 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560601) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560601_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560601_10_valid : leaf_relativeHlawka320Band0BoxCap560601_10.Valid model_relativeHlawka320Band0BoxCap560601 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560601) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560601_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560601_11_valid : leaf_relativeHlawka320Band0BoxCap560601_11.Valid model_relativeHlawka320Band0BoxCap560601 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560601) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560601_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560601_12_valid : leaf_relativeHlawka320Band0BoxCap560601_12.Valid model_relativeHlawka320Band0BoxCap560601 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560601) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560601_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560601_13_valid : leaf_relativeHlawka320Band0BoxCap560601_13.Valid model_relativeHlawka320Band0BoxCap560601 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560601) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560601_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560601_14_valid : leaf_relativeHlawka320Band0BoxCap560601_14.Valid model_relativeHlawka320Band0BoxCap560601 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560601) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560601_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560601_15_valid : leaf_relativeHlawka320Band0BoxCap560601_15.Valid model_relativeHlawka320Band0BoxCap560601 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560601) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560601_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560601_16_valid : leaf_relativeHlawka320Band0BoxCap560601_16.Valid model_relativeHlawka320Band0BoxCap560601 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560601) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560601_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560601_17_valid : leaf_relativeHlawka320Band0BoxCap560601_17.Valid model_relativeHlawka320Band0BoxCap560601 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560601) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560601_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560601_18_valid : leaf_relativeHlawka320Band0BoxCap560601_18.Valid model_relativeHlawka320Band0BoxCap560601 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560601) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560601_18 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560601_19_valid : leaf_relativeHlawka320Band0BoxCap560601_19.Valid model_relativeHlawka320Band0BoxCap560601 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560601) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560601_19 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560601_20_valid : leaf_relativeHlawka320Band0BoxCap560601_20.Valid model_relativeHlawka320Band0BoxCap560601 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560601) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560601_20 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560601_21_valid : leaf_relativeHlawka320Band0BoxCap560601_21.Valid model_relativeHlawka320Band0BoxCap560601 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560601) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560601_21 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560601_22_valid : leaf_relativeHlawka320Band0BoxCap560601_22.Valid model_relativeHlawka320Band0BoxCap560601 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560601) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560601_22 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560601_23_valid : leaf_relativeHlawka320Band0BoxCap560601_23.Valid model_relativeHlawka320Band0BoxCap560601 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560601) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560601_23 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560601_24_valid : leaf_relativeHlawka320Band0BoxCap560601_24.Valid model_relativeHlawka320Band0BoxCap560601 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560601) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560601_24 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560601_25_valid : leaf_relativeHlawka320Band0BoxCap560601_25.Valid model_relativeHlawka320Band0BoxCap560601 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560601) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560601_25 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560601_26_valid : leaf_relativeHlawka320Band0BoxCap560601_26.Valid model_relativeHlawka320Band0BoxCap560601 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560601) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560601_26 (by decide +kernel)

private theorem valid_relativeHlawka320Band0BoxCap560601 : tree_relativeHlawka320Band0BoxCap560601.Valid model_relativeHlawka320Band0BoxCap560601 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560601_0_valid,⟨leaf_relativeHlawka320Band0BoxCap560601_1_valid,leaf_relativeHlawka320Band0BoxCap560601_2_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560601_3_valid,⟨leaf_relativeHlawka320Band0BoxCap560601_4_valid,leaf_relativeHlawka320Band0BoxCap560601_5_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560601_6_valid,leaf_relativeHlawka320Band0BoxCap560601_7_valid⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560601_8_valid,⟨leaf_relativeHlawka320Band0BoxCap560601_9_valid,leaf_relativeHlawka320Band0BoxCap560601_10_valid⟩⟩,⟨leaf_relativeHlawka320Band0BoxCap560601_11_valid,⟨leaf_relativeHlawka320Band0BoxCap560601_12_valid,leaf_relativeHlawka320Band0BoxCap560601_13_valid⟩⟩⟩⟩⟩⟩,leaf_relativeHlawka320Band0BoxCap560601_14_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560601_15_valid,leaf_relativeHlawka320Band0BoxCap560601_16_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560601_17_valid,leaf_relativeHlawka320Band0BoxCap560601_18_valid⟩,leaf_relativeHlawka320Band0BoxCap560601_19_valid⟩⟩,⟨leaf_relativeHlawka320Band0BoxCap560601_20_valid,leaf_relativeHlawka320Band0BoxCap560601_21_valid⟩⟩,leaf_relativeHlawka320Band0BoxCap560601_22_valid⟩,⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560601_23_valid,leaf_relativeHlawka320Band0BoxCap560601_24_valid⟩,leaf_relativeHlawka320Band0BoxCap560601_25_valid⟩,leaf_relativeHlawka320Band0BoxCap560601_26_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band0BoxCap560601 (p : ℝ) (hpa : (103/32 : ℝ)≤p) (hpb : p≤(2061/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (6023303/5150000 : ℝ) (14773617/6437500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0BoxCap560601.orders model_relativeHlawka320Band0BoxCap560601.signs := by
    simpa only [model_relativeHlawka320Band0BoxCap560601,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0BoxCap560601.orders model_relativeHlawka320Band0BoxCap560601.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0BoxCap560601.orders model_relativeHlawka320Band0BoxCap560601.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0BoxCap560601.caps j).Valid (103/32 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0BoxCap560600_0_valid
    · exact cap_relativeHlawka320Band0BoxCap560600_1_valid
    · exact cap_relativeHlawka320Band0BoxCap560600_4_valid
    · exact cap_relativeHlawka320Band0BoxCap560600_5_valid
    · exact cap_relativeHlawka320Band0BoxCap560600_6_valid
    · exact cap_relativeHlawka320Band0BoxCap560600_7_valid
    · exact cap_relativeHlawka320Band0BoxCap560600_9_valid
    · exact cap_relativeHlawka320Band0BoxCap560600_10_valid
    · exact cap_relativeHlawka320Band0BoxCap560600_11_valid
    · exact cap_relativeHlawka320Band0BoxCap560600_12_valid
    · exact cap_relativeHlawka320Band0BoxCap560600_13_valid
  have hExtra : model_relativeHlawka320Band0BoxCap560601.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0BoxCap560601.extra.bound := by
    simp only [model_relativeHlawka320Band0BoxCap560601,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0BoxCap560601.signs i (model_relativeHlawka320Band0BoxCap560601.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0BoxCap560601 p (103/32 : ℝ) (2061/640:ℚ) (2061/1421:ℚ) supportGridRelative2061d640n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative2061d640n128,support_relativeHlawka320Band0BoxCap560601,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0BoxCap560601 valid_relativeHlawka320Band0BoxCap560601
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (103/32 : ℝ)≤p) (hb : p≤(2061/640 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,1,0]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (6023303/5150000 : ℝ) (14773617/6437500 : ℝ) (709413/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320Band0BoxCap560600 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band0BoxCap560601 p ha hb X h he ht

#print axioms solution
