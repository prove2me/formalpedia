-- Prove2me | solution 1 for Hlawka330.b3r20
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:08:17.435445+00:00
-- url     : https://prove2.me/submissions/71663d85-7c8c-4a98-bd50-dec7496b8202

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

def gridExponentsRelative277d80n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10110024875499, 10110024875502), (10220396657283, 10220396657286), (10331113757990, 10331113757993),
  (10442174609604, 10442174609607), (10553577663072, 10553577663075), (10665321387936, 10665321387939), (10777404271967, 10777404271970),
  (10889824820823, 10889824820826), (11002581557699, 11002581557702), (11115673022997, 11115673023000), (11229097774005, 11229097774008),
  (11342854384579, 11342854384582), (11456941444833, 11456941444836), (11571357560846, 11571357560849), (11686101354364, 11686101354367),
  (11801171462517, 11801171462520), (11916566537544, 11916566537547), (12032285246518, 12032285246521), (12148326271088, 12148326271091),
  (12264688307213, 12264688307216), (12381370064920, 12381370064923), (12498370268053, 12498370268056), (12615687654034, 12615687654037),
  (12733320973632, 12733320973635), (12851268990733, 12851268990736), (12969530482118, 12969530482121), (13088104237247, 13088104237250),
  (13206989058042, 13206989058045), (13326183758683, 13326183758686), (13445687165407, 13445687165410), (13565498116305, 13565498116308),
  (13685615461133, 13685615461136), (13806038061117, 13806038061120), (13926764788775, 13926764788778), (14047794527730, 14047794527733),
  (14169126172537, 14169126172540), (14290758628507, 14290758628510), (14412690811539, 14412690811542), (14534921647957, 14534921647960),
  (14657450074341, 14657450074344), (14780275037375, 14780275037378), (14903395493691, 14903395493694), (15026810409711, 15026810409714),
  (15150518761507, 15150518761510), (15274519534649, 15274519534652), (15398811724064, 15398811724067), (15523394333899, 15523394333902),
  (15648266377379, 15648266377382), (15773426876678, 15773426876681), (15898874862786, 15898874862789), (16024609375378, 16024609375381),
  (16150629462692, 16150629462695), (16276934181404, 16276934181407), (16403522596503, 16403522596506), (16530393781181, 16530393781184),
  (16657546816707, 16657546816710), (16784980792319, 16784980792322), (16912694805113, 16912694805116), (17040687959926, 17040687959929),
  (17168959369238, 17168959369241), (17297508153060, 17297508153063), (17426333438832, 17426333438835), (17555434361322, 17555434361325),
  (17684810062527, 17684810062530), (17814459691573, 17814459691576), (17944382404623, 17944382404626), (18074577364777, 18074577364780),
  (18205043741985, 18205043741988), (18335780712955, 18335780712958), (18466787461062, 18466787461065), (18598063176260, 18598063176263),
  (18729607055002, 18729607055005), (18861418300147, 18861418300150), (18993496120886, 18993496120889), (19125839732652, 19125839732655),
  (19258448357048, 19258448357051), (19391321221763, 19391321221766), (19524457560498, 19524457560501), (19657856612889, 19657856612892),
  (19791517624431, 19791517624434), (19925439846408, 19925439846411), (20059622535821, 20059622535824), (20194064955312, 20194064955315),
  (20328766373102, 20328766373105), (20463726062918, 20463726062921), (20598943303927, 20598943303930), (20734417380669, 20734417380672),
  (20870147582996, 20870147582999), (21006133206002, 21006133206005), (21142373549965, 21142373549968), (21278867920285, 21278867920288),
  (21415615627421, 21415615627424), (21552615986832, 21552615986835), (21689868318919, 21689868318922), (21827371948967, 21827371948970),
  (21965126207089, 21965126207092), (22103130428168, 22103130428171), (22241383951802, 22241383951805), (22379886122253, 22379886122256),
  (22518636288390, 22518636288393), (22657633803639, 22657633803642), (22796878025929, 22796878025932), (22936368317645, 22936368317648),
  (23076104045573, 23076104045576), (23216084580855, 23216084580858), (23356309298937, 23356309298940), (23496777579524, 23496777579527),
  (23637488806532, 23637488806535), (23778442368041, 23778442368044), (23919637656251, 23919637656254), (24061074067435, 24061074067438),
  (24202751001895, 24202751001898), (24344667863920, 24344667863923), (24486824061745, 24486824061748), (24629219007500, 24629219007503),
  (24771852117180, 24771852117183), (24914722810594, 24914722810597), (25057830511332, 25057830511335), (25201174646720, 25201174646723),
  (25344754647782, 25344754647785), (25488569949203, 25488569949206), (25632619989291, 25632619989294), (25776904209934, 25776904209937),
  (25921422056572, 25921422056575), (26066172978152, 26066172978155), (26211156427097, 26211156427100), (26356371859268, 26356371859271),
  (26501818733930, 26501818733933)
]

def supportGridRelative277d80n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative277d80n128[i.val]!⟩

theorem supportGridValidRelative277d80n128 : supportGridRelative277d80n128.Valid (277/197:ℚ) (277/197:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (553/160 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2220733860551/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (15211392059/100000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12220733860551/10000000000000 : ℝ) ^ (553/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12220733860551/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(553/160:ℚ)) ⟨12220733860551, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13741873066451/10000000000000 : ℝ) ^ (553/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13741873066451/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(553/160:ℚ)) ⟨13741873066451, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (553/160 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(4795433807/3815700000:ℚ),(6722619783/3179750000:ℚ),(727283/1000000:ℚ),(2220733860551/10000000000000:ℚ),(15211392059/100000000000:ℚ)⟩
private def cap_relativeHlawka330Band3Box0200_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000005851/5000000000000:ℚ),(957873/100000000:ℚ),(17501/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0200_0_valid : cap_relativeHlawka330Band3Box0200_0.Valid (553/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0200_0) (p:=(553/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1512603943/2000000000000:ℚ)⟩,⟨(83009950517/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83009950517/10000000000000:ℚ),(1512603943/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0200_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000001331/5000000000000:ℚ),(17501/10000000:ℚ),(17501/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0200_1_valid : cap_relativeHlawka330Band3Box0200_1.Valid (553/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0200_1) (p:=(553/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1512603943/2000000000000:ℚ)⟩,⟨(1512603943/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1512603943/2000000000000:ℚ),(1512603943/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0200_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000005851/5000000000000:ℚ),(17501/10000000:ℚ),(957873/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0200_2_valid : cap_relativeHlawka330Band3Box0200_2.Valid (553/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0200_2) (p:=(553/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(83009950517/10000000000000:ℚ)⟩,⟨(1512603943/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1512603943/2000000000000:ℚ),(83009950517/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0200_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(499021420911/500000000000:ℚ),(1740737/100000000:ℚ),(43729/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0200_3_valid : cap_relativeHlawka330Band3Box0200_3.Valid (553/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0200_3) (p:=(553/160:ℚ)) (caps:=![⟨(1512603943/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1512603943/2000000000000:ℚ),(1512603943/2000000000000:ℚ)⟩,⟨(83009950517/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83009950517/10000000000000:ℚ),(1512603943/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0200_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4990214208617/5000000000000:ℚ),(957361/100000000:ℚ),(1740737/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0200_4_valid : cap_relativeHlawka330Band3Box0200_4.Valid (553/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0200_4) (p:=(553/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1512603943/2000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(83009950517/10000000000000:ℚ)⟩,⟨(83009950517/10000000000000:ℚ),(1512603943/2000000000000:ℚ)⟩,⟨(83009950517/10000000000000:ℚ),(83009950517/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0200_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000005851/5000000000000:ℚ),(957873/100000000:ℚ),(957873/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0200_5_valid : cap_relativeHlawka330Band3Box0200_5.Valid (553/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0200_5) (p:=(553/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(83009950517/10000000000000:ℚ)⟩,⟨(83009950517/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83009950517/10000000000000:ℚ),(83009950517/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0200_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(4990214207581/5000000000000:ℚ),(1740737/100000000:ℚ),(31881/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0200_6_valid : cap_relativeHlawka330Band3Box0200_6.Valid (553/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0200_6) (p:=(553/160:ℚ)) (caps:=![⟨(1512603943/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1512603943/2000000000000:ℚ),(689065189/10000000000000:ℚ)⟩,⟨(83009950517/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83009950517/10000000000000:ℚ),(689065189/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0200_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4989320766783/5000000000000:ℚ),(435163/25000000:ℚ),(1242/390625:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0200_7_valid : cap_relativeHlawka330Band3Box0200_7.Valid (553/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0200_7) (p:=(553/160:ℚ)) (caps:=![⟨(1512603943/2000000000000:ℚ),(689065189/10000000000000:ℚ)⟩,⟨(1512603943/2000000000000:ℚ),(1512603943/2000000000000:ℚ)⟩,⟨(83009950517/10000000000000:ℚ),(689065189/10000000000000:ℚ)⟩,⟨(83009950517/10000000000000:ℚ),(1512603943/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0200_8 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(62255493317/62500000000:ℚ),(869903/50000000:ℚ),(869903/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0200_8_valid : cap_relativeHlawka330Band3Box0200_8.Valid (553/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0200_8) (p:=(553/160:ℚ)) (caps:=![⟨(1512603943/2000000000000:ℚ),(1512603943/2000000000000:ℚ)⟩,⟨(1512603943/2000000000000:ℚ),(83009950517/10000000000000:ℚ)⟩,⟨(83009950517/10000000000000:ℚ),(1512603943/2000000000000:ℚ)⟩,⟨(83009950517/10000000000000:ℚ),(83009950517/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0200_9 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4990214208617/5000000000000:ℚ),(1740737/100000000:ℚ),(957361/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0200_9_valid : cap_relativeHlawka330Band3Box0200_9.Valid (553/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0200_9) (p:=(553/160:ℚ)) (caps:=![⟨(1512603943/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1512603943/2000000000000:ℚ),(83009950517/10000000000000:ℚ)⟩,⟨(83009950517/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83009950517/10000000000000:ℚ),(83009950517/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0200_10 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(499021420911/500000000000:ℚ),(43729/25000000:ℚ),(1740737/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0200_10_valid : cap_relativeHlawka330Band3Box0200_10.Valid (553/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0200_10) (p:=(553/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1512603943/2000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(83009950517/10000000000000:ℚ)⟩,⟨(1512603943/2000000000000:ℚ),(1512603943/2000000000000:ℚ)⟩,⟨(1512603943/2000000000000:ℚ),(83009950517/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0200 : ChartReplay 128 134 11 where
  parameters := θ
  orders := ![![0,2,1],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative277d80n128 (by decide) (277/197:ℚ) 6682112107268565504777670641931551861311905753404503026988036045611548289314350783154042489314164173373833968803693498129408828605343494307184186981008601989934469864492641305826426132719984970155334158421817812780445301569743451969045444925390936948485494352640729032312264595843756444257932949243826815723556904373057141718396242815652313434021236737211408860186203934829422941420712513305992247745903042548791274129128257121334541296497496824011817804771224490882358039376800205563151516465115669607461263870899886912181657324714256269519301182617232719114482419487680850362140879428312233592408807709807169506832889759789089211480890765339561076793884012984301687613325445612391414349879138990832127405730758545464149920977327819262137998155937491325022051960680544455626865167735981473782037647552131239680046228757726609594274113444096512329289306182763186533457954786948156507403197683613555609862981268367496670721902633828828222003921928855677067370244006308375280823691238463621088067960008564605023192826034778442308399091560752898112282969673399204601244341879430182966193183931835522692944651032222048688348566586219365070629437795569121847872019058268593579637701879720433911250729751476339450649962584688747130671271227164931154268935824597324029734440806864791128267745826690923938832330791721198034746223267879861902286840163883381074621394613813962334497233123092741513294215321756550239100428899881740320969603068289358312322048277952790781906109203167799953933296842584840942305301416769939099158181387684957277607936953953258862020358137614803737184379228795518813851812185638949325876022803660122049489683139465584042566410199879260226412489381800118953281213959430330760394688918622217628749167911418869580769201851903872675479672991216214374508121640422076100247794548316704021745019434611362101510723542226117612054494831108063704108772646565883314629776941394042146319539629853428637916202688197363787907109964164995570985103082582437726643265399023130541839357908733574370979331449415322391058163135674416617218447323640922463341710194252522610800300696160692739314290964269719217003216716774086880712896855366199157063085484297138661183038322880902846721705178756133329932722671630102356537289066051243506648223248055074421739769273920463001604972030767970282676413989301590346029502904049249854499282562157443993429133317864784821810239556390520570041596703048175481602051655896652639658831004813072160105917358374490437763256259030617716434797432319751544966628092890674624826403569638382131913837943648296437513669015549438053929565448969291978217884254349859481561108390833393608926872117697030215075911316488548053991862302383636884890948006576571106701976291072026009462382844943849296575638119061126263120033222065424089797575830188932943194626360791808509182285948193255008967843352474666772021477611792017287157926021867667926886861559388074410956792842681094343888460296678822729837578245381210212326934699597468808373369858198807938865453012483122715365280084514045126736597970073780690058046828937801668211888290421519922066905299266508428155304871697838706472714162982571238536249457395538407631861843992624143984497477483196148024885633116418109590054156060342856816659111089241179930333331812791638751507462856508125465942852259954095800739750788406378722492782377642279517235228893976942588854586010929216798846407514491813399344316705423608588187514489594714296599746338721706408749658793969697140097453650342074867087864160 j.val
  caps := ![cap_relativeHlawka330Band3Box0200_0,cap_relativeHlawka330Band3Box0200_1,cap_relativeHlawka330Band3Box0200_2,cap_relativeHlawka330Band3Box0200_3,cap_relativeHlawka330Band3Box0200_4,cap_relativeHlawka330Band3Box0200_5,cap_relativeHlawka330Band3Box0200_6,cap_relativeHlawka330Band3Box0200_7,cap_relativeHlawka330Band3Box0200_8,cap_relativeHlawka330Band3Box0200_9,cap_relativeHlawka330Band3Box0200_10]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0200_0 : ReplayLeaf 134 11 := (decodeReplayLeaf 16 3942210045422619195539466631410428065806598958318253670722837179767313079053957807766845025880099363521698826076328277476000345008016832312621335030650580017233540008038765269596235119705890234956033474238930894882175548691268767279732046024806656 (-2887536196737891417295137/635950000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0200_1 : ReplayLeaf 134 11 := (decodeReplayLeaf 16 3942245859953264169034047912329843582614476524176962882230012738704359699710788035868553601724561451087382818400593609631843896534243685755636682771691732455475880039596383351683917198453815833215276087046948856221886341132458506434309133765579008 (-1443781191744130082930139/317975000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0200_2 : ReplayLeaf 134 11 := (decodeReplayLeaf 16 3926081446902983168927303598987655232833562235670586531320543034114772882423157180847956785396022982061022740601363168426259824292824994915261859911444104312064230398199604404637596193244177099744608875563004417472598088855679130039533767687123074 (-718930639466057827535463/158987500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0200_3 : ReplayLeaf 134 11 := (decodeReplayLeaf 16 3940690311164413379171783900770234394730150309177470410791296768323104024536924350465979652798256108203662928547392104920465199245223204217172173609589006859755536672650782909899433664489589505816274829909560812590250119591912917370753753768399109 (-721605752939607910170463/158987500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0200_4 : ReplayLeaf 134 11 := (decodeReplayLeaf 16 3941767143401460560115678438704012532222858261789835579379618039679222153547700912435134662949620781281462685341116854895863521106115329769205343994279080442590520895688026161937335793725511122635137191422437730389220913008396516983737454196822273 (-2887211775543974477974859/635950000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0200_5 : ReplayLeaf 134 11 := (decodeReplayLeaf 16 3941072107084557750907216285742985555642828021295965788321564179649153505204179018747217053800692957196485725501788506304189270211503994517548509347711814349818555056282793556176173718990716932994435651247218936681561883659672016741950602758389888 (-288670269733412430340979/63595000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0200_6 : ReplayLeaf 134 11 := (decodeReplayLeaf 16 3941826348076483645119292085201504446971539481573410665635712751185902589297273497953943642359813853992077092297551955879303684628430593541637600838456019080535380551368372427528875615854172439822934480323885604380323473475639358116323090098426113 (-1443627620001800504397879/317975000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0200_7 : ReplayLeaf 134 11 := (decodeReplayLeaf 16 3942234138834144489403755159860704998853469696391780662618837358170421160321426705801887377421263985363613645700257762564267015831930059756710831363065591093221831515446529663792853944496327316480852052945127188613790587748914577719988839138070785 (-288755382409773756807979/63595000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0200_8 : ReplayLeaf 134 11 := (decodeReplayLeaf 16 3941840699935672598786504327492085919662570513860829345187487327020698930210514924254391665766786202175014656974965323186823790627959287027642272575085121193296629150711416279309570259549334982148676527960538183172822138663340867381293256611217536 (-288726562865544277801437/63595000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0200_9 : ReplayLeaf 134 11 := (decodeReplayLeaf 16 3940930672247173053053349186476855202148484245102572776914086199177840001584262615714512270425878341010739722827689150397013179939046789105789069304944204712146378404810296856449895239098760450195358318870894178275888564905158858928053304138535169 (-1443299539658162958020379/317975000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0200_10 : ReplayLeaf 134 11 := (decodeReplayLeaf 16 3940692108402677938807635621730213119919009943422926999609164472884986403557659381971014171619684341781322929058203739345945985931222775269581168252869837015350753980582967284284397614001069516210061178165689995242323976914531245667562248769958016 (-2886424350831114478030689/635950000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0200_11 : ReplayLeaf 134 11 := (decodeReplayLeaf 16 3941459841705057045357891654020759949698497046737690463115173481482160709928520168424363234371844459885023306862422653682254333972452472707214794085375798266403540454844353792296992993228323499966565232167894055669724234655079172935716253981872385 (-2886986664258576039164859/635950000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0200_12 : ReplayLeaf 134 11 := (decodeReplayLeaf 16 3941314604015691199578335588389769099977408199466148080053564944784410777985480175689008841454575988928809841266465825088192415565292314084864065179106599744174175013166598567233952220266444894147974995521088466037303225405550058409950008181133571 (-144344015689498957411281/31797500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0200_13 : ReplayLeaf 134 11 := (decodeReplayLeaf 16 3942116250422725118819742384393873439616501327729452867108136164030284018599181102559990311238430538140210340280748947478546839469456227779988539365102827549383692579356417613360771563005053614853033655352792790099367868078651045615900581521436802 (-2887467486477220415186713/635950000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0200_14 : ReplayLeaf 134 11 := (decodeReplayLeaf 16 3940530226724161271985215761279960562488818895202970256677907620264086904734906202043700075749196497103969186676125031793318389592070017387586034462880482404545150247882667479533484000149660519033685299135889218584884395338744910327611851657318656 (-2886305774658245872804719/635950000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0200_15 : ReplayLeaf 134 11 := (decodeReplayLeaf 16 3941157176362439742462233248022365640283118903674652664035165260697767815666938606140162239695292515185547579057457656660060437507807623328499296384197163448736140333350897737516115479645387089676543140368327161427732256685030845821367601977495808 (-2886764995934757902715969/635950000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0200_16 : ReplayLeaf 134 11 := (decodeReplayLeaf 16 3942006827264004457375122729468733434715813000238950005710098891701098878231960444224061769371959149377038010206170160961289349355209449716221592507759212360832903068846609601115258798716845930419816947758610942581053215608887550081268552538919168 (-2887387302551969951457753/635950000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0200_17 : ReplayLeaf 134 11 := (decodeReplayLeaf 16 3941899930657627990504780829625423114860761416954619313107578209814386045134769575832426512313915546330470119364706503192232709463452946249870248692826387637075998136818831301827984597472457477826684697748380869886918555012371344308118064037703810 (-2887309015125067164455139/635950000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0200 : ChartTree 134 11 :=
  .split 2 false
    (.split 1 true
      (.split 0 true
        (.split 1 false
          (.leaf leaf_relativeHlawka330Band3Box0200_0)
          (.leaf leaf_relativeHlawka330Band3Box0200_1))
        (.leaf leaf_relativeHlawka330Band3Box0200_2))
      (.leaf leaf_relativeHlawka330Band3Box0200_3))
    (.split 1 true
      (.split 0 true
        (.split 2 true
          (.split 1 false
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band3Box0200_4)
              (.leaf leaf_relativeHlawka330Band3Box0200_5))
            (.split 0 false
              (.split 2 true
                (.leaf leaf_relativeHlawka330Band3Box0200_6)
                (.leaf leaf_relativeHlawka330Band3Box0200_7))
              (.leaf leaf_relativeHlawka330Band3Box0200_8)))
          (.split 1 false
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band3Box0200_9)
              (.leaf leaf_relativeHlawka330Band3Box0200_10))
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band3Box0200_11)
              (.leaf leaf_relativeHlawka330Band3Box0200_12))))
        (.leaf leaf_relativeHlawka330Band3Box0200_13))
      (.split 0 true
        (.split 2 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band3Box0200_14)
            (.leaf leaf_relativeHlawka330Band3Box0200_15))
          (.leaf leaf_relativeHlawka330Band3Box0200_16))
        (.leaf leaf_relativeHlawka330Band3Box0200_17)))

private def supportIndex_relativeHlawka330Band3Box0200 {n : ℕ} (start : ℕ) (h : start+n≤134)
    (j : Fin n) : Fin 134 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0200_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0200.support (supportIndex_relativeHlawka330Band3Box0200 0 (by decide) j)).witness).Valid supportGridRelative277d80n128 (277/197:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0200_through128 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0200.support (supportIndex_relativeHlawka330Band3Box0200 64 (by decide) j)).witness).Valid supportGridRelative277d80n128 (277/197:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0200_through134 : ∀ j : Fin 6, ((model_relativeHlawka330Band3Box0200.support (supportIndex_relativeHlawka330Band3Box0200 128 (by decide) j)).witness).Valid supportGridRelative277d80n128 (277/197:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0200 : ∀ j, ((model_relativeHlawka330Band3Box0200.support j).witness).Valid supportGridRelative277d80n128 (277/197:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0200 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0200_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0200 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0200_through128 a
    rwa [hEq] at hValid
  by_cases ht134 : j.val<134
  · let a : Fin 6 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0200 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0200_through134 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0200_0_valid : leaf_relativeHlawka330Band3Box0200_0.Valid model_relativeHlawka330Band3Box0200 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0200) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false) leaf_relativeHlawka330Band3Box0200_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0200_1_valid : leaf_relativeHlawka330Band3Box0200_1.Valid model_relativeHlawka330Band3Box0200 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0200) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band3Box0200_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0200_2_valid : leaf_relativeHlawka330Band3Box0200_2.Valid model_relativeHlawka330Band3Box0200 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0200) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka330Band3Box0200_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0200_3_valid : leaf_relativeHlawka330Band3Box0200_3.Valid model_relativeHlawka330Band3Box0200 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0200) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band3Box0200_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0200_4_valid : leaf_relativeHlawka330Band3Box0200_4.Valid model_relativeHlawka330Band3Box0200 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0200) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band3Box0200_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0200_5_valid : leaf_relativeHlawka330Band3Box0200_5.Valid model_relativeHlawka330Band3Box0200 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0200) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band3Box0200_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0200_6_valid : leaf_relativeHlawka330Band3Box0200_6.Valid model_relativeHlawka330Band3Box0200 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0200) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka330Band3Box0200_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0200_7_valid : leaf_relativeHlawka330Band3Box0200_7.Valid model_relativeHlawka330Band3Box0200 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0200) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band3Box0200_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0200_8_valid : leaf_relativeHlawka330Band3Box0200_8.Valid model_relativeHlawka330Band3Box0200 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0200) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band3Box0200_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0200_9_valid : leaf_relativeHlawka330Band3Box0200_9.Valid model_relativeHlawka330Band3Box0200 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0200) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band3Box0200_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0200_10_valid : leaf_relativeHlawka330Band3Box0200_10.Valid model_relativeHlawka330Band3Box0200 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0200) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band3Box0200_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0200_11_valid : leaf_relativeHlawka330Band3Box0200_11.Valid model_relativeHlawka330Band3Box0200 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0200) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band3Box0200_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0200_12_valid : leaf_relativeHlawka330Band3Box0200_12.Valid model_relativeHlawka330Band3Box0200 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0200) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band3Box0200_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0200_13_valid : leaf_relativeHlawka330Band3Box0200_13.Valid model_relativeHlawka330Band3Box0200 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0200) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka330Band3Box0200_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0200_14_valid : leaf_relativeHlawka330Band3Box0200_14.Valid model_relativeHlawka330Band3Box0200 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0200) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band3Box0200_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0200_15_valid : leaf_relativeHlawka330Band3Box0200_15.Valid model_relativeHlawka330Band3Box0200 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0200) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band3Box0200_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0200_16_valid : leaf_relativeHlawka330Band3Box0200_16.Valid model_relativeHlawka330Band3Box0200 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0200) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka330Band3Box0200_16 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0200_17_valid : leaf_relativeHlawka330Band3Box0200_17.Valid model_relativeHlawka330Band3Box0200 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0200) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka330Band3Box0200_17 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0200 : tree_relativeHlawka330Band3Box0200.Valid model_relativeHlawka330Band3Box0200 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0200_0_valid,leaf_relativeHlawka330Band3Box0200_1_valid⟩,leaf_relativeHlawka330Band3Box0200_2_valid⟩,leaf_relativeHlawka330Band3Box0200_3_valid⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0200_4_valid,leaf_relativeHlawka330Band3Box0200_5_valid⟩,⟨⟨leaf_relativeHlawka330Band3Box0200_6_valid,leaf_relativeHlawka330Band3Box0200_7_valid⟩,leaf_relativeHlawka330Band3Box0200_8_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band3Box0200_9_valid,leaf_relativeHlawka330Band3Box0200_10_valid⟩,⟨leaf_relativeHlawka330Band3Box0200_11_valid,leaf_relativeHlawka330Band3Box0200_12_valid⟩⟩⟩,leaf_relativeHlawka330Band3Box0200_13_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band3Box0200_14_valid,leaf_relativeHlawka330Band3Box0200_15_valid⟩,leaf_relativeHlawka330Band3Box0200_16_valid⟩,leaf_relativeHlawka330Band3Box0200_17_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0200 (p : ℝ) (hpa : (553/160 : ℝ)≤p) (hpb : p≤(277/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (4795433807/3815700000 : ℝ) (6722619783/3179750000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0200.orders model_relativeHlawka330Band3Box0200.signs := by
    simpa only [model_relativeHlawka330Band3Box0200,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0200.orders model_relativeHlawka330Band3Box0200.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0200.orders model_relativeHlawka330Band3Box0200.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0200.caps j).Valid (553/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0200_0_valid
    · exact cap_relativeHlawka330Band3Box0200_1_valid
    · exact cap_relativeHlawka330Band3Box0200_2_valid
    · exact cap_relativeHlawka330Band3Box0200_3_valid
    · exact cap_relativeHlawka330Band3Box0200_4_valid
    · exact cap_relativeHlawka330Band3Box0200_5_valid
    · exact cap_relativeHlawka330Band3Box0200_6_valid
    · exact cap_relativeHlawka330Band3Box0200_7_valid
    · exact cap_relativeHlawka330Band3Box0200_8_valid
    · exact cap_relativeHlawka330Band3Box0200_9_valid
    · exact cap_relativeHlawka330Band3Box0200_10_valid
  have hExtra : model_relativeHlawka330Band3Box0200.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0200.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0200,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0200.signs i (model_relativeHlawka330Band3Box0200.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0200 p (553/160 : ℝ) (277/80:ℚ) (277/197:ℚ) supportGridRelative277d80n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative277d80n128,support_relativeHlawka330Band3Box0200,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0200 valid_relativeHlawka330Band3Box0200
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (553/160 : ℝ)≤p) (hb : p≤(277/80 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,2,0],![2,1,0]]]
    let E : Fin 1 → Prop := ![((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (4795433807/3815700000 : ℝ) (6722619783/3179750000 : ℝ) (727283/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band3Box0200 p ha hb X h he ht

#print axioms solution
