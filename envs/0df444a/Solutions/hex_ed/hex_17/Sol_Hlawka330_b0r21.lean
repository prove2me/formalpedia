-- Prove2me | solution 1 for Hlawka330.b0r21
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:56:18.558631+00:00
-- url     : https://prove2.me/submissions/f5dad463-5db3-4bfe-88e4-03394151ba19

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

def gridExponentsRelative53d16n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10112097540340, 10112097540343), (10224571486363, 10224571486366), (10337420191945, 10337420191948),
  (10450642030698, 10450642030701), (10564235395580, 10564235395583), (10678198698519, 10678198698522), (10792530370054, 10792530370057),
  (10907228858977, 10907228858980), (11022292631987, 11022292631990), (11137720173358, 11137720173361), (11253509984606, 11253509984609),
  (11369660584175, 11369660584178), (11486170507124, 11486170507127), (11603038304822, 11603038304825), (11720262544657, 11720262544660),
  (11837841809744, 11837841809747), (11955774698646, 11955774698649), (12074059825099, 12074059825102), (12192695817746, 12192695817749),
  (12311681319877, 12311681319880), (12431014989171, 12431014989174), (12550695497451, 12550695497454), (12670721530440, 12670721530443),
  (12791091787525, 12791091787528), (12911804981526, 12911804981529), (13032859838468, 13032859838471), (13154255097365, 13154255097368),
  (13275989510000, 13275989510003), (13398061840716, 13398061840719), (13520470866213, 13520470866216), (13643215375342, 13643215375345),
  (13766294168913, 13766294168916), (13889706059499, 13889706059502), (14013449871254, 14013449871257), (14137524439721, 14137524439724),
  (14261928611658, 14261928611661), (14386661244862, 14386661244865), (14511721207994, 14511721207997), (14637107380415, 14637107380418),
  (14762818652018, 14762818652021), (14888853923065, 14888853923068), (15015212104035, 15015212104038), (15141892115466, 15141892115469),
  (15268892887804, 15268892887807), (15396213361253, 15396213361256), (15523852485636, 15523852485639), (15651809220246, 15651809220249),
  (15780082533711, 15780082533714), (15908671403856, 15908671403859), (16037574817571, 16037574817574), (16166791770676, 16166791770679),
  (16296321267801, 16296321267804), (16426162322250, 16426162322253), (16556313955884, 16556313955887), (16686775199002, 16686775199005),
  (16817545090215, 16817545090218), (16948622676336, 16948622676339), (17080007012265, 17080007012268), (17211697160876, 17211697160879),
  (17343692192907, 17343692192910), (17475991186854, 17475991186857), (17608593228866, 17608593228869), (17741497412638, 17741497412641),
  (17874702839314, 17874702839317), (18008208617382, 18008208617385), (18142013862583, 18142013862586), (18276117697808, 18276117697811),
  (18410519253008, 18410519253011), (18545217665102, 18545217665105), (18680212077880, 18680212077883), (18815501641923, 18815501641926),
  (18951085514506, 18951085514509), (19086962859520, 19086962859523), (19223132847383, 19223132847386), (19359594654955, 19359594654958),
  (19496347465463, 19496347465466), (19633390468414, 19633390468417), (19770722859520, 19770722859523), (19908343840622, 19908343840625),
  (20046252619609, 20046252619612), (20184448410345, 20184448410348), (20322930432601, 20322930432604), (20461697911974, 20461697911977),
  (20600750079821, 20600750079824), (20740086173189, 20740086173192), (20879705434747, 20879705434750), (21019607112715, 21019607112718),
  (21159790460800, 21159790460803), (21300254738132, 21300254738135), (21440999209197, 21440999209200), (21582023143776, 21582023143779),
  (21723325816882, 21723325816885), (21864906508697, 21864906508700), (22006764504516, 22006764504519), (22148899094686, 22148899094689),
  (22291309574545, 22291309574548), (22433995244368, 22433995244371), (22576955409311, 22576955409314), (22720189379353, 22720189379356),
  (22863696469243, 22863696469246), (23007475998445, 23007475998448), (23151527291088, 23151527291091), (23295849675908, 23295849675911),
  (23440442486204, 23440442486207), (23585305059784, 23585305059787), (23730436738912, 23730436738915), (23875836870266, 23875836870269),
  (24021504804884, 24021504804887), (24167439898118, 24167439898121), (24313641509590, 24313641509593), (24460109003142, 24460109003145),
  (24606841746792, 24606841746795), (24753839112691, 24753839112694), (24901100477077, 24901100477080), (25048625220231, 25048625220234),
  (25196412726437, 25196412726440), (25344462383938, 25344462383941), (25492773584892, 25492773584895), (25641345725337, 25641345725340),
  (25790178205146, 25790178205149), (25939270427990, 25939270427993), (26088621801294, 26088621801297), (26238231736206, 26238231736209),
  (26388099647552, 26388099647555), (26538224953803, 26538224953806), (26688607077034, 26688607077037), (26839245442893, 26839245442896),
  (26990139480557, 26990139480560)
]

def supportGridRelative53d16n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative53d16n128[i.val]!⟩

theorem supportGridValidRelative53d16n128 : supportGridRelative53d16n128.Valid (53/37:ℚ) (53/37:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (529/160 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (583108287357/2500000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (402261761287/2500000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (3083108287357/2500000000000 : ℝ) ^ (529/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3083108287357/2500000000000:ℚ)) (y:=(2:ℚ)) (p:=(529/160:ℚ)) ⟨3083108287357, 2500000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (871342512161/625000000000 : ℝ) ^ (529/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(871342512161/625000000000:ℚ)) (y:=(3:ℚ)) (p:=(529/160:ℚ)) ⟨871342512161, 625000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (529/160 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(699073747/581900000:ℚ),(2583790557/1163800000:ℚ),(22401/31250:ℚ),(583108287357/2500000000000:ℚ),(402261761287/2500000000000:ℚ)⟩
private def cap_relativeHlawka330Band0Box0210_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000002783/5000000000000:ℚ),(124947/50000000:ℚ),(1232031/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0210_0_valid : cap_relativeHlawka330Band0Box0210_0.Valid (529/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0210_0) (p:=(529/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(102197236831/10000000000000:ℚ)⟩,⟨(10331389393/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10331389393/10000000000000:ℚ),(102197236831/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0210_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000002783/5000000000000:ℚ),(124947/50000000:ℚ),(124947/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0210_1_valid : cap_relativeHlawka330Band0Box0210_1.Valid (529/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0210_1) (p:=(529/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10331389393/10000000000000:ℚ)⟩,⟨(10331389393/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10331389393/10000000000000:ℚ),(10331389393/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0210_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4987723290283/5000000000000:ℚ),(276771/12500000:ℚ),(49943/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0210_2_valid : cap_relativeHlawka330Band0Box0210_2.Valid (529/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0210_2) (p:=(529/160:ℚ)) (caps:=![⟨(10331389393/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10331389393/10000000000000:ℚ),(10331389393/10000000000000:ℚ)⟩,⟨(102197236831/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(102197236831/10000000000000:ℚ),(10331389393/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0210_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000002783/5000000000000:ℚ),(1232031/100000000:ℚ),(124947/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0210_3_valid : cap_relativeHlawka330Band0Box0210_3.Valid (529/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0210_3) (p:=(529/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10331389393/10000000000000:ℚ)⟩,⟨(102197236831/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(102197236831/10000000000000:ℚ),(10331389393/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0210_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4987723295289/5000000000000:ℚ),(307787/25000000:ℚ),(276771/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0210_4_valid : cap_relativeHlawka330Band0Box0210_4.Valid (529/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0210_4) (p:=(529/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(10331389393/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(102197236831/10000000000000:ℚ)⟩,⟨(102197236831/10000000000000:ℚ),(10331389393/10000000000000:ℚ)⟩,⟨(102197236831/10000000000000:ℚ),(102197236831/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0210_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000077/10000000000000:ℚ),(1232031/100000000:ℚ),(1232031/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0210_5_valid : cap_relativeHlawka330Band0Box0210_5.Valid (529/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0210_5) (p:=(529/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(102197236831/10000000000000:ℚ)⟩,⟨(102197236831/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(102197236831/10000000000000:ℚ),(102197236831/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0210_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4975465282789/5000000000000:ℚ),(1106291/50000000:ℚ),(1106291/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0210_6_valid : cap_relativeHlawka330Band0Box0210_6.Valid (529/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0210_6) (p:=(529/160:ℚ)) (caps:=![⟨(10331389393/10000000000000:ℚ),(10331389393/10000000000000:ℚ)⟩,⟨(10331389393/10000000000000:ℚ),(102197236831/10000000000000:ℚ)⟩,⟨(102197236831/10000000000000:ℚ),(10331389393/10000000000000:ℚ)⟩,⟨(102197236831/10000000000000:ℚ),(102197236831/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0210_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4987723295289/5000000000000:ℚ),(276771/12500000:ℚ),(307787/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0210_7_valid : cap_relativeHlawka330Band0Box0210_7.Valid (529/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0210_7) (p:=(529/160:ℚ)) (caps:=![⟨(10331389393/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10331389393/10000000000000:ℚ),(102197236831/10000000000000:ℚ)⟩,⟨(102197236831/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(102197236831/10000000000000:ℚ),(102197236831/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band0Box0210 : ChartReplay 128 142 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative53d16n128 (by decide) (53/37:ℚ) 9043610966039202991698264226718438628814665569477156159350444447852631089528142374990072755725549592359554826140554604350772301527661004633155590393132181129351603766220476205664555040331742129457921124344280240291067453721411538578826612678675246926764227852411759292985789402892134804968444214125367463560221956425081212966151525586797315145768997989833468482773338763550133018504432737027687931690699259299668807049819159306647950209520588209606625005794228401361176620116419086355791962489066094987219699653667526919166337802292242131668170903711828513013039348583665564790136094727825267489826051722908315395971458771278754100792361216663831290135186152907935507864972087628569283469356559067235931936574394192147697062875184552823273128279704037791294622483957599269741276071134437932926153646059367231361948651762399883436582802831138989998445539439030237334648658048950618478487884858848373238230354106547816582997489364666738009431251345803681389682603120200611305384822170024342851449395083290601334336415124757885108389107185546988407964004150579022204759723120928520394649439384042673569369662547961666746903942511045871788998987142722616381244048469886993014973864581871413146154242046185134280393733020199679021594379861030831174942762313860781201786147949694131476306905112551639673137957943765753404668239312077695974846139994317320973207319261829180179680285297440140100880200459999354888665785180259709527788188655309835597006284495838202101867779427402892370403255205055694176907683630600356779868952709864270444756809964132231186729009420862131678688126113737015981837348236244801762652494233428665473243940129333028610518733815361583178046292435940808040281669731426281270672289315141511971240339120043049848741732702528105030003457442799806888826270817103361986262675743755096308691770972056812856422056860812998784620779628411699035917879637456677612504190588052040708619110286086126182617990749484496759807021447077616624234316909754526803048248198292815002712787480743961454586753921543812219807539618496543477859674322816326283229384490524007811385949588105636359229518173475040332844670460365939401299285389211922338924892350861284053146381895948982699997939756293256704918586709663389057621503082176397864081290542243570050286338393315261130636904503758317683518286291614745395394364038473556838053323133388831485439903626281551827410646892835867970805757201444129868867254769385435300655174709046598555846143072063111649836164387320830764523184032428495829587817064672328968319031439582374865257375669748631391601378092767526210091377979697192700494910865972748016666279696340757010652727583279269030798914722827465241044515194189828919047887881064576637038886474680451603312856832518670195219041511953571888272940311463635795827719418497089633134115491716385150742952327094041815099470206713755686342730829645168614798146832569664034519550544580742650788926202078075850133132804068078659625006897259545704447321481713318391317938983196613168409646113917327129612792215672930291165079343020760028179289258926161089213752862537772652044061833895940029035062341536151021739493006234156288890282855942759958038137758492895189631944275868600270935179131226385151617791092898799700811630580102185754370865728464857363071045356802790272824311958618196985374174720275914894413501265436958199139188430891188422769548415896967948077392059282145163014850553472225146031791978594544751438889390926281605970467663226396956187476071015808064927765428696671701125190716026680003255633090989381683089298732174932866507547598084947580398472329833358851255583755143528454838628051557486822501522370164350075412556904245183352509297917293770513946420629182666192816 j.val
  caps := ![cap_relativeHlawka330Band0Box0210_0,cap_relativeHlawka330Band0Box0210_1,cap_relativeHlawka330Band0Box0210_2,cap_relativeHlawka330Band0Box0210_3,cap_relativeHlawka330Band0Box0210_4,cap_relativeHlawka330Band0Box0210_5,cap_relativeHlawka330Band0Box0210_6,cap_relativeHlawka330Band0Box0210_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0210_0 : ReplayLeaf 142 8 := (decodeReplayLeaf 16 3653539692987884513690142860727631026983899224137562777819800614901969165567400895622373962713619315391400976267732625802753826824173009029158932806843131056927217282668369551789224431603295143685290341566372662268774267073735595681842324289273985 (-1530406854701608606614807/363687500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0210_1 : ReplayLeaf 142 8 := (decodeReplayLeaf 16 3653348560605429472306229515010458321742690328070298056159741241064022853335903467881184049203771729976322738135429568289078673990374772178718058518960411521948267671349539314741090390524286499785430636728681773831774485039933268946354808706789505 (-3060653586881608135614807/727375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0210_2 : ReplayLeaf 142 8 := (decodeReplayLeaf 16 3653649324522056286641106404455372338182411296804661002851961755993170550247959434598930621911442495348397668113222979208709296746916741396839971493456950420255088638899319178092480156487289191127068242357106775352506032468560778736331904317931649 (-3060905557617249916127307/727375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0210_3 : ReplayLeaf 142 8 := (decodeReplayLeaf 16 3653437068078253556703317706981781270782969625755787063579379120120397544387458261205116533281118526913316299275702308408974354107029010392199208014884641618231755819229799446789605409983482265737374692114940756414858691031201437250437164945911937 (-1530363885282547923321057/363687500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0210_4 : ReplayLeaf 142 8 := (decodeReplayLeaf 16 3643077786718147252622424794220199768298753679601173481566716401621238432236476024516090339831480352431110713744245738095695546877007183526263623177916118608017625524601286017734526508211764663296663198301832496687244631629122153939332859346940033 (-610409830661261800494159/145475000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0210_5 : ReplayLeaf 142 8 := (decodeReplayLeaf 16 3653474106814673612544908286286031895556094096521798163690071268889689929020163641535816341663745458670138095897547344776627635790531479443254849177044210630185829781988917201000141214628374189844201525482035253896078824199469154006787280888307841 (-1530379393350399042918063/363687500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0210_6 : ReplayLeaf 142 8 := (decodeReplayLeaf 16 3652696814288478912396960396694548601880354675896136968279928279250843003010902814623186680735537951538122814171002608788724541411196824379375378581547452397526983781479669837880012855455964770337687700372731813103262976468032167282171870452736258 (-3060107576173957519989807/727375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0210_7 : ReplayLeaf 142 8 := (decodeReplayLeaf 16 3652150323621227473525134105503869196768414341341794391750228432917233874697083043354409300965480420263895004805616635773687639221602238037601359598278238504518390360419304964908514078120135802142190334140510733625917480162911914680184279371964674 (-1529824889185680979258557/363687500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0210_8 : ReplayLeaf 142 8 := (decodeReplayLeaf 16 3653262970388920235218976323920286071329431159053249893987487957396898040794924856021220387844943010891949291515000388292740479779928065031866686272396532277463110682732604161263008638000631383155276486624686350998655588897879082152227126291292418 (-3060581885742971945960193/727375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0210_9 : ReplayLeaf 142 8 := (decodeReplayLeaf 16 3652633129541258256132414869497681808936505033309373289367652712578942324450271082471083922550730653285853879142862442892610883473916061055982568261901895771330265100393441200408172756459605243761519740553402342019839304795370039930978468621017346 (-3060054237990854592602307/727375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0210_10 : ReplayLeaf 142 8 := (decodeReplayLeaf 16 3652031836130387197563783182665706747709218106503496844993603480505842557214346284405595297848364799686128401892412382942308642876663885416843648102587842805058614747875799909439095572661382620808223387010361019522121324276327555142440297817419906 (-3059550525370792564164807/727375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0210_11 : ReplayLeaf 142 8 := (decodeReplayLeaf 16 3651891729686502511517019892796447212190905446360467798595639225494476680035910344793760641220215521777466268453058367272455883298043777503241590605174171456313607200323437411546055139778761642633910622039932030906036890277996158451457998354997510 (-3059433056709545551991181/727375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0210_12 : ReplayLeaf 142 8 := (decodeReplayLeaf 16 3652360782826765772141665415778577001338521500027488967264951313402463161520931053092593257733423966746357888940082649351091063940447301758917721008369289190089006990907556493761882311263466557712108806665487601407555293824085263008640352731705474 (-3059826101941097308841181/727375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0210_13 : ReplayLeaf 142 8 := (decodeReplayLeaf 16 3652285246725768297874777124788061230702407036135796013120417244092184714854558154195919894375298738103378530906983927600567467824283318196680888276044215793307354389739627396882882399070956525071683187621087859089505390143715918789147304794087686 (-611952550719459691456659/145475000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0210_14 : ReplayLeaf 142 8 := (decodeReplayLeaf 16 3649992960482877022099994311992410401656261065984953495762130902926201930576920044658832078611477252176246300407972077451073630657264213062828008127298379763751921933873519642398611671086698439775070226061882980446577749600823706720193404218466567 (-3057842347276106125959669/727375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0210_15 : ReplayLeaf 142 8 := (decodeReplayLeaf 16 3652571658783205311231188550942805080565754746842780745284263637921049548425740553811160502696789074720304259566556860959043714606489510089750191605377334351476291029831281236905277900857890457593173853570498311004717634177829196451784192623993090 (-3060002723964374793483819/727375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0210_16 : ReplayLeaf 142 8 := (decodeReplayLeaf 16 3652289362140925776924371098684019616149671658119689262575093536922511051770752308336911933623844902207263347201489880764504592240560231163138635559265229476087032483872172442151234322543753453002644917303712253340265054710981954553067804742738182 (-3059766269944767314216181/727375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0210_17 : ReplayLeaf 142 8 := (decodeReplayLeaf 16 3647638760684100290015331573416551604390415677323535190348393378046235542561317923992301413912761856288847317231343677911763672665097712789748144626878371981715790963022919973574940337102619146378080723870118914658845322755557328518856547127615751 (-244469609642398163613/58190000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0210 : ChartTree 142 8 :=
  .split 0 false
    (.split 1 true
      (.split 2 true
        (.split 1 false
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band0Box0210_0)
            (.leaf leaf_relativeHlawka330Band0Box0210_1))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band0Box0210_2)
            (.leaf leaf_relativeHlawka330Band0Box0210_3)))
        (.leaf leaf_relativeHlawka330Band0Box0210_4))
      (.leaf leaf_relativeHlawka330Band0Box0210_5))
    (.split 1 true
      (.split 2 true
        (.split 0 true
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band0Box0210_6)
              (.leaf leaf_relativeHlawka330Band0Box0210_7))
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band0Box0210_8)
              (.leaf leaf_relativeHlawka330Band0Box0210_9)))
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band0Box0210_10)
              (.leaf leaf_relativeHlawka330Band0Box0210_11))
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band0Box0210_12)
              (.leaf leaf_relativeHlawka330Band0Box0210_13))))
        (.leaf leaf_relativeHlawka330Band0Box0210_14))
      (.split 2 true
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band0Box0210_15)
          (.leaf leaf_relativeHlawka330Band0Box0210_16))
        (.leaf leaf_relativeHlawka330Band0Box0210_17)))

private def supportIndex_relativeHlawka330Band0Box0210 {n : ℕ} (start : ℕ) (h : start+n≤142)
    (j : Fin n) : Fin 142 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box0210_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0210.support (supportIndex_relativeHlawka330Band0Box0210 0 (by decide) j)).witness).Valid supportGridRelative53d16n128 (53/37:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0210_through128 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0210.support (supportIndex_relativeHlawka330Band0Box0210 64 (by decide) j)).witness).Valid supportGridRelative53d16n128 (53/37:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0210_through142 : ∀ j : Fin 14, ((model_relativeHlawka330Band0Box0210.support (supportIndex_relativeHlawka330Band0Box0210 128 (by decide) j)).witness).Valid supportGridRelative53d16n128 (53/37:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0210 : ∀ j, ((model_relativeHlawka330Band0Box0210.support j).witness).Valid supportGridRelative53d16n128 (53/37:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0210 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0210_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0210 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0210_through128 a
    rwa [hEq] at hValid
  by_cases ht142 : j.val<142
  · let a : Fin 14 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0210 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0210_through142 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box0210_0_valid : leaf_relativeHlawka330Band0Box0210_0.Valid model_relativeHlawka330Band0Box0210 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0210) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band0Box0210_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0210_1_valid : leaf_relativeHlawka330Band0Box0210_1.Valid model_relativeHlawka330Band0Box0210 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0210) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band0Box0210_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0210_2_valid : leaf_relativeHlawka330Band0Box0210_2.Valid model_relativeHlawka330Band0Box0210 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0210) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band0Box0210_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0210_3_valid : leaf_relativeHlawka330Band0Box0210_3.Valid model_relativeHlawka330Band0Box0210 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0210) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band0Box0210_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0210_4_valid : leaf_relativeHlawka330Band0Box0210_4.Valid model_relativeHlawka330Band0Box0210 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0210) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band0Box0210_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0210_5_valid : leaf_relativeHlawka330Band0Box0210_5.Valid model_relativeHlawka330Band0Box0210 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0210) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka330Band0Box0210_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0210_6_valid : leaf_relativeHlawka330Band0Box0210_6.Valid model_relativeHlawka330Band0Box0210 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0210) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band0Box0210_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0210_7_valid : leaf_relativeHlawka330Band0Box0210_7.Valid model_relativeHlawka330Band0Box0210 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0210) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band0Box0210_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0210_8_valid : leaf_relativeHlawka330Band0Box0210_8.Valid model_relativeHlawka330Band0Box0210 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0210) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band0Box0210_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0210_9_valid : leaf_relativeHlawka330Band0Box0210_9.Valid model_relativeHlawka330Band0Box0210 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0210) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band0Box0210_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0210_10_valid : leaf_relativeHlawka330Band0Box0210_10.Valid model_relativeHlawka330Band0Box0210 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0210) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band0Box0210_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0210_11_valid : leaf_relativeHlawka330Band0Box0210_11.Valid model_relativeHlawka330Band0Box0210 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0210) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band0Box0210_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0210_12_valid : leaf_relativeHlawka330Band0Box0210_12.Valid model_relativeHlawka330Band0Box0210 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0210) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band0Box0210_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0210_13_valid : leaf_relativeHlawka330Band0Box0210_13.Valid model_relativeHlawka330Band0Box0210 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0210) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band0Box0210_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0210_14_valid : leaf_relativeHlawka330Band0Box0210_14.Valid model_relativeHlawka330Band0Box0210 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0210) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band0Box0210_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0210_15_valid : leaf_relativeHlawka330Band0Box0210_15.Valid model_relativeHlawka330Band0Box0210 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0210) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false) leaf_relativeHlawka330Band0Box0210_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0210_16_valid : leaf_relativeHlawka330Band0Box0210_16.Valid model_relativeHlawka330Band0Box0210 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0210) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka330Band0Box0210_16 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0210_17_valid : leaf_relativeHlawka330Band0Box0210_17.Valid model_relativeHlawka330Band0Box0210 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0210) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka330Band0Box0210_17 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0210 : tree_relativeHlawka330Band0Box0210.Valid model_relativeHlawka330Band0Box0210 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0210_0_valid,leaf_relativeHlawka330Band0Box0210_1_valid⟩,⟨leaf_relativeHlawka330Band0Box0210_2_valid,leaf_relativeHlawka330Band0Box0210_3_valid⟩⟩,leaf_relativeHlawka330Band0Box0210_4_valid⟩,leaf_relativeHlawka330Band0Box0210_5_valid⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0210_6_valid,leaf_relativeHlawka330Band0Box0210_7_valid⟩,⟨leaf_relativeHlawka330Band0Box0210_8_valid,leaf_relativeHlawka330Band0Box0210_9_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band0Box0210_10_valid,leaf_relativeHlawka330Band0Box0210_11_valid⟩,⟨leaf_relativeHlawka330Band0Box0210_12_valid,leaf_relativeHlawka330Band0Box0210_13_valid⟩⟩⟩,leaf_relativeHlawka330Band0Box0210_14_valid⟩,⟨⟨leaf_relativeHlawka330Band0Box0210_15_valid,leaf_relativeHlawka330Band0Box0210_16_valid⟩,leaf_relativeHlawka330Band0Box0210_17_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0210 (p : ℝ) (hpa : (529/160 : ℝ)≤p) (hpb : p≤(53/16 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (699073747/581900000 : ℝ) (2583790557/1163800000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0210.orders model_relativeHlawka330Band0Box0210.signs := by
    simpa only [model_relativeHlawka330Band0Box0210,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0210.orders model_relativeHlawka330Band0Box0210.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0210.orders model_relativeHlawka330Band0Box0210.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0210.caps j).Valid (529/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0210_0_valid
    · exact cap_relativeHlawka330Band0Box0210_1_valid
    · exact cap_relativeHlawka330Band0Box0210_2_valid
    · exact cap_relativeHlawka330Band0Box0210_3_valid
    · exact cap_relativeHlawka330Band0Box0210_4_valid
    · exact cap_relativeHlawka330Band0Box0210_5_valid
    · exact cap_relativeHlawka330Band0Box0210_6_valid
    · exact cap_relativeHlawka330Band0Box0210_7_valid
  have hExtra : model_relativeHlawka330Band0Box0210.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0210.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0210,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0210.signs i (model_relativeHlawka330Band0Box0210.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0210 p (529/160 : ℝ) (53/16:ℚ) (53/37:ℚ) supportGridRelative53d16n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative53d16n128,support_relativeHlawka330Band0Box0210,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0210 valid_relativeHlawka330Band0Box0210
private def cap_relativeHlawka330Band0Box0211_6 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4992761366337/5000000000000:ℚ),(352019/25000000:ℚ),(49943/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0211_6_valid : cap_relativeHlawka330Band0Box0211_6.Valid (529/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0211_6) (p:=(529/160:ℚ)) (caps:=![⟨(10331389393/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10331389393/10000000000000:ℚ),(10331389393/10000000000000:ℚ)⟩,⟨(4934810371/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4934810371/1250000000000:ℚ),(10331389393/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0211_7 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(622205893839/625000000000:ℚ),(3020259/100000000:ℚ),(249209/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0211_7_valid : cap_relativeHlawka330Band0Box0211_7.Valid (529/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0211_7) (p:=(529/160:ℚ)) (caps:=![⟨(4934810371/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4934810371/1250000000000:ℚ),(10331389393/10000000000000:ℚ)⟩,⟨(102197236831/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(102197236831/10000000000000:ℚ),(10331389393/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0211_8 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4987723290283/5000000000000:ℚ),(49943/20000000:ℚ),(276771/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0211_8_valid : cap_relativeHlawka330Band0Box0211_8.Valid (529/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0211_8) (p:=(529/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(10331389393/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(102197236831/10000000000000:ℚ)⟩,⟨(10331389393/10000000000000:ℚ),(10331389393/10000000000000:ℚ)⟩,⟨(10331389393/10000000000000:ℚ),(102197236831/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band0Box0211 : ChartReplay 128 116 11 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative53d16n128 (by decide) (53/37:ℚ) 313719911553444206411000085092148212889953634024475690242398634440118477305515176231887383513946262404298996900507876293887218898670796943419302497485513318996547607648392223687601428109115773347247548702524562612734418918744808131030371513670019069188711272135151890312366220724051495468032419166211419832385094584844979828371677450965690135796454000785170335543488123890604698214927697661022699521312754299062757404414426631885161000552471718662610127125498485781017018998705761893131437663412876102708471894551270180799339838713386128607186857733832554537706648989446677914007730486345481207260332176533895868899493626930647146860738337039182401708619737149113866856153837419325496062742953636648326100302811280782599059281364571722730132734706434513986148454002212456126068410834981462847716446992250406676586352672365400693880774622903777082483220311744281235441014103564297660405777061903317735600476270354743834769906342874731490844713896469934799238365296945374943821265585654535169505821889721654326081157256385484858945822178774250391322345164462956365230866889050616334612623731949933700604949619165006362490829920776811500847911388309165530026194903506576176629539805602169013987390352860538248024377924344531058783242769697526755321049971629447885132309078652409419860014533329376057769565551046003312158541686058271376037533956666532317055578164491618012352112128125114569326985197037501456035918190264717930146423997657720787484452245064540186973124349374953528628145178223208570148682927912649759297220754902088272737930639471044576205613475939952565906711370075967183620647719766599609648599113203262138316248684922106579759917598495009314204208742638154310646964813812436315785803352697198167859991905081671382387602869079354968557089094795138234161464933225897796528111696627172394238035353426276979642419209903583280821971285537667551030572226251907643137683343506566137091408896209042326300682876396411399903652943211359348498261679009436395393872291985795091708407844945478285821827555206241855857724714019916083898792946119249747487372441684094089413109137185504765338932088012455247299356591040521595147126769246877054692805061937919315066927168278601288419229808916745787272648977355422072255411862881547101233885198114921648970173519803254586347740868694577531402208885067947648320103601492563170677685043118390767414019811797706628483953254192745738622556697374217486538358114388423928429670062415432303852626954889057242952391933398413492141721648161642087956780640069770570562464593660563812227768436148788489734567848644931273553910811683686027239583252450534778700854122029107144304900862919496371473492595042725718193410566496167484396093007738199488426971980401173353417169318965704502293610687999116342981784479811788097309502507339059183561713653743926361700923772783982758695967887091128030903395489000207168777630150074311162647258056844916682253663626373421567690802060974393654376899282120298951298380343805155790593149765483180334240711128945217801699031553333900 j.val
  caps := ![cap_relativeHlawka330Band0Box0210_3,cap_relativeHlawka330Band0Box0210_1,cap_relativeHlawka330Band0Box0210_0,cap_relativeHlawka330Band0Box0210_2,cap_relativeHlawka330Band0Box0210_4,cap_relativeHlawka330Band0Box0210_5,cap_relativeHlawka330Band0Box0211_6,cap_relativeHlawka330Band0Box0211_7,cap_relativeHlawka330Band0Box0211_8,cap_relativeHlawka330Band0Box0210_6,cap_relativeHlawka330Band0Box0210_7]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0211_0 : ReplayLeaf 116 11 := (decodeReplayLeaf 16 3652605363512408618875163377716975937081063760548789649160194620833667678340758192441540610313598629101612288094842170353021079907754735257860093450265681137249100176739724294304663682104037313709376281156563879797878299425950743075866451972546816 (-3060030968385464544552307/727375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0211_1 : ReplayLeaf 116 11 := (decodeReplayLeaf 16 3652599320624329014407638599285656790623055466730567381402369664403290153894795956500947001458412278405162180401687882634801863143029700425199445372485590688669571499409924409644339357812460641281327871925449745560888810568824388467838705870921984 (-3060025872847952948931921/727375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0211_2 : ReplayLeaf 116 11 := (decodeReplayLeaf 16 3640131175512099071239058147842812007769136141170607245871692627009981390485645088451720594827781343366703644808925313688129547768188538692178319792537396578253660880713089875899414192163098707307235794561861874192087927407666675793203121263603842 (-243966440195619383997/58190000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0211_3 : ReplayLeaf 116 11 := (decodeReplayLeaf 16 3651550566979307667387496054286500621502987211122799678756652733154310847507158187015523419028756542670705377811261734252773623684961130100235897733144225350656893589277366134877061615773506537626171269190723137730568810912128500551473297001111813 (-3059147262221731478841181/727375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0211_4 : ReplayLeaf 116 11 := (decodeReplayLeaf 16 3653340355822045456541429704938322869852534122622123178368712842230161539874720626480439143495600628777690992476097762249829915984601832819220309333813650767037515247275722588566392109739466349599280637365626401573194706040577843471493470066925825 (-9564520953325016946339/2273046875000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0211_5 : ReplayLeaf 116 11 := (decodeReplayLeaf 16 3651224928243214416758759256747028533822840546204371202146491642353432406945399847119545425788708807424993262463127308094598676701414811710129107923349516514541124687247100984184550633723553993559982575382885467654414383588517799382569728548364545 (-95589828114540601806189/22730468750000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0211_6 : ReplayLeaf 116 11 := (decodeReplayLeaf 16 3647538506045224038805313452451703907057761772576395593652055056336297114395250694684147688249406293878678778133105696286717826126915527724072986808325685502437491821750639954574869833023671171606569281315944325816623817785378303511796215395020930 (-3055786118447829754689807/727375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0211_7 : ReplayLeaf 116 11 := (decodeReplayLeaf 16 3653569334395793221153532924961976501566755522798003978253631018692546596763153044589315201180224569137852159646798076396649552097100325152615441604814984183367485367294070064179342220848552196413758830878536383507856442373214498405239470278140161 (-3060838565405940551723827/727375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0211_8 : ReplayLeaf 116 11 := (decodeReplayLeaf 16 3652040353476948221492086521449857122922666536554131909904959341557832307027836622917751211640286105902502453954486181738957140839237961050595543801022487519900312700151031382898282885470761224977385486168109456542885949006213997874242381427859713 (-3059557625368115830770741/727375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0211_9 : ReplayLeaf 116 11 := (decodeReplayLeaf 16 3648659227361644042594179461943231313067152693128723733967657676455749620643279523001271681349150309536812105612800361476192177429846794806353820142807368937157413248889384491953669203279741360571171785816413836535190200138243309328952106273169538 (-1528362520263588160477307/363687500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0211_10 : ReplayLeaf 116 11 := (decodeReplayLeaf 16 3652696710100753482908406922228712321068820147297865775458453058068411271184922932644203361101083603063083557951312151299768015484071076062426773533243761558825883528899450158169569846370235177979392647958883894147602973333043054274192637013352706 (-61202150499324320001/14547500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0211_11 : ReplayLeaf 116 11 := (decodeReplayLeaf 16 3652972911761089752822615542991976079980458678210848089389879043833662195923336850010581632651816201789494128535525260786856843532493687566039941617661262704821127916600289417735417613990200481248630280559181479621787950417206497272438659780272386 (-765084723659028223432747/181843750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0211_12 : ReplayLeaf 116 11 := (decodeReplayLeaf 16 3652813999432750139664097870842081156984146464694530506064247182171718021121062241609948648269984928463245127347616008568325767848012577960550338435336347260684482905687094419208669704569104337711428726790881952144690033915394856941998440395026560 (-3060205754392638755127307/727375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0211_13 : ReplayLeaf 116 11 := (decodeReplayLeaf 16 3651449348603971234083560434966639787267111526213173268106383564129407491454392604461122172289915611112720723018782019285442570514995136744671257042731366310443740778960769086035404095167234988499449771924774605215581884928637184564058237745717376 (-1529531228359725596321319/363687500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0211_14 : ReplayLeaf 116 11 := (decodeReplayLeaf 16 3652207262213220995625748255396972589419589639632036296516832406185784057890063535829469493938640223556542720462965602344494919971510460771738462471162782095359643825270373714135025561855271762645198032509271289103473089233015022441730513157579010 (-61193948668722733797/14547500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0211_15 : ReplayLeaf 116 11 := (decodeReplayLeaf 16 3652680274487053276258555092733792351815788796368910773010341568903358440138053303090853997124864683695087252539318956228158987082814004704528570840192278671569124620773368093599004479662674647072405833118723434446637695838368731839712283501355266 (-612018733917876939759159/145475000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0211_16 : ReplayLeaf 116 11 := (decodeReplayLeaf 16 3653170113078555962901553187273660758327013630905483040051100643454876016861749207250486594488783199667131150212039749610608242415455183908857990716308099604371341858141422085440501707222161855759684510311805294192213163699059208802390577769177346 (-1530252058693512547686813/363687500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0211_17 : ReplayLeaf 116 11 := (decodeReplayLeaf 16 3653346841507959156311226300536521996541029356047666587861339022803280611950737501684652448702709724727437632541617989681430991339137055007141959343571854616693393095144837595711034024288101540182408077246468956946465631306542470293776203302629504 (-3060652175304207606066181/727375000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0211 : ChartTree 116 11 :=
  .split 2 false
    (.split 1 true
      (.split 0 true
        (.split 1 false
          (.leaf leaf_relativeHlawka330Band0Box0211_0)
          (.leaf leaf_relativeHlawka330Band0Box0211_1))
        (.leaf leaf_relativeHlawka330Band0Box0211_2))
      (.leaf leaf_relativeHlawka330Band0Box0211_3))
    (.split 1 true
      (.split 0 false
        (.split 2 true
          (.split 1 false
            (.split 0 true
              (.split 2 false
                (.leaf leaf_relativeHlawka330Band0Box0211_4)
                (.leaf leaf_relativeHlawka330Band0Box0211_5))
              (.leaf leaf_relativeHlawka330Band0Box0211_6))
            (.split 0 true
              (.split 2 false
                (.leaf leaf_relativeHlawka330Band0Box0211_7)
                (.leaf leaf_relativeHlawka330Band0Box0211_8))
              (.leaf leaf_relativeHlawka330Band0Box0211_9)))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band0Box0211_10)
            (.leaf leaf_relativeHlawka330Band0Box0211_11)))
        (.split 2 true
          (.leaf leaf_relativeHlawka330Band0Box0211_12)
          (.leaf leaf_relativeHlawka330Band0Box0211_13)))
      (.split 0 false
        (.split 2 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band0Box0211_14)
            (.leaf leaf_relativeHlawka330Band0Box0211_15))
          (.leaf leaf_relativeHlawka330Band0Box0211_16))
        (.leaf leaf_relativeHlawka330Band0Box0211_17)))

private def supportIndex_relativeHlawka330Band0Box0211 {n : ℕ} (start : ℕ) (h : start+n≤116)
    (j : Fin n) : Fin 116 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box0211_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0211.support (supportIndex_relativeHlawka330Band0Box0211 0 (by decide) j)).witness).Valid supportGridRelative53d16n128 (53/37:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0211_through116 : ∀ j : Fin 52, ((model_relativeHlawka330Band0Box0211.support (supportIndex_relativeHlawka330Band0Box0211 64 (by decide) j)).witness).Valid supportGridRelative53d16n128 (53/37:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0211 : ∀ j, ((model_relativeHlawka330Band0Box0211.support j).witness).Valid supportGridRelative53d16n128 (53/37:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0211 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0211_through64 a
    rwa [hEq] at hValid
  by_cases ht116 : j.val<116
  · let a : Fin 52 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0211 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0211_through116 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box0211_0_valid : leaf_relativeHlawka330Band0Box0211_0.Valid model_relativeHlawka330Band0Box0211 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0211) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false) leaf_relativeHlawka330Band0Box0211_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0211_1_valid : leaf_relativeHlawka330Band0Box0211_1.Valid model_relativeHlawka330Band0Box0211 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0211) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band0Box0211_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0211_2_valid : leaf_relativeHlawka330Band0Box0211_2.Valid model_relativeHlawka330Band0Box0211 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0211) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka330Band0Box0211_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0211_3_valid : leaf_relativeHlawka330Band0Box0211_3.Valid model_relativeHlawka330Band0Box0211 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0211) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band0Box0211_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0211_4_valid : leaf_relativeHlawka330Band0Box0211_4.Valid model_relativeHlawka330Band0Box0211 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0211) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false) leaf_relativeHlawka330Band0Box0211_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0211_5_valid : leaf_relativeHlawka330Band0Box0211_5.Valid model_relativeHlawka330Band0Box0211 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0211) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka330Band0Box0211_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0211_6_valid : leaf_relativeHlawka330Band0Box0211_6.Valid model_relativeHlawka330Band0Box0211 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0211) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka330Band0Box0211_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0211_7_valid : leaf_relativeHlawka330Band0Box0211_7.Valid model_relativeHlawka330Band0Box0211 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0211) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false false) leaf_relativeHlawka330Band0Box0211_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0211_8_valid : leaf_relativeHlawka330Band0Box0211_8.Valid model_relativeHlawka330Band0Box0211 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0211) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka330Band0Box0211_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0211_9_valid : leaf_relativeHlawka330Band0Box0211_9.Valid model_relativeHlawka330Band0Box0211 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0211) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka330Band0Box0211_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0211_10_valid : leaf_relativeHlawka330Band0Box0211_10.Valid model_relativeHlawka330Band0Box0211 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0211) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false) leaf_relativeHlawka330Band0Box0211_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0211_11_valid : leaf_relativeHlawka330Band0Box0211_11.Valid model_relativeHlawka330Band0Box0211 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0211) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false true) leaf_relativeHlawka330Band0Box0211_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0211_12_valid : leaf_relativeHlawka330Band0Box0211_12.Valid model_relativeHlawka330Band0Box0211 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0211) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 2 true false) leaf_relativeHlawka330Band0Box0211_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0211_13_valid : leaf_relativeHlawka330Band0Box0211_13.Valid model_relativeHlawka330Band0Box0211 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0211) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka330Band0Box0211_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0211_14_valid : leaf_relativeHlawka330Band0Box0211_14.Valid model_relativeHlawka330Band0Box0211 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0211) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band0Box0211_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0211_15_valid : leaf_relativeHlawka330Band0Box0211_15.Valid model_relativeHlawka330Band0Box0211 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0211) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band0Box0211_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0211_16_valid : leaf_relativeHlawka330Band0Box0211_16.Valid model_relativeHlawka330Band0Box0211 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0211) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band0Box0211_16 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0211_17_valid : leaf_relativeHlawka330Band0Box0211_17.Valid model_relativeHlawka330Band0Box0211 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0211) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false true) leaf_relativeHlawka330Band0Box0211_17 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0211 : tree_relativeHlawka330Band0Box0211.Valid model_relativeHlawka330Band0Box0211 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0211_0_valid,leaf_relativeHlawka330Band0Box0211_1_valid⟩,leaf_relativeHlawka330Band0Box0211_2_valid⟩,leaf_relativeHlawka330Band0Box0211_3_valid⟩,⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0211_4_valid,leaf_relativeHlawka330Band0Box0211_5_valid⟩,leaf_relativeHlawka330Band0Box0211_6_valid⟩,⟨⟨leaf_relativeHlawka330Band0Box0211_7_valid,leaf_relativeHlawka330Band0Box0211_8_valid⟩,leaf_relativeHlawka330Band0Box0211_9_valid⟩⟩,⟨leaf_relativeHlawka330Band0Box0211_10_valid,leaf_relativeHlawka330Band0Box0211_11_valid⟩⟩,⟨leaf_relativeHlawka330Band0Box0211_12_valid,leaf_relativeHlawka330Band0Box0211_13_valid⟩⟩,⟨⟨⟨leaf_relativeHlawka330Band0Box0211_14_valid,leaf_relativeHlawka330Band0Box0211_15_valid⟩,leaf_relativeHlawka330Band0Box0211_16_valid⟩,leaf_relativeHlawka330Band0Box0211_17_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0211 (p : ℝ) (hpa : (529/160 : ℝ)≤p) (hpb : p≤(53/16 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (699073747/581900000 : ℝ) (2583790557/1163800000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0211.orders model_relativeHlawka330Band0Box0211.signs := by
    simpa only [model_relativeHlawka330Band0Box0211,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0211.orders model_relativeHlawka330Band0Box0211.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0211.orders model_relativeHlawka330Band0Box0211.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0211.caps j).Valid (529/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0210_3_valid
    · exact cap_relativeHlawka330Band0Box0210_1_valid
    · exact cap_relativeHlawka330Band0Box0210_0_valid
    · exact cap_relativeHlawka330Band0Box0210_2_valid
    · exact cap_relativeHlawka330Band0Box0210_4_valid
    · exact cap_relativeHlawka330Band0Box0210_5_valid
    · exact cap_relativeHlawka330Band0Box0211_6_valid
    · exact cap_relativeHlawka330Band0Box0211_7_valid
    · exact cap_relativeHlawka330Band0Box0211_8_valid
    · exact cap_relativeHlawka330Band0Box0210_6_valid
    · exact cap_relativeHlawka330Band0Box0210_7_valid
  have hExtra : model_relativeHlawka330Band0Box0211.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0211.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0211,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0211.signs i (model_relativeHlawka330Band0Box0211.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0211 p (529/160 : ℝ) (53/16:ℚ) (53/37:ℚ) supportGridRelative53d16n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative53d16n128,support_relativeHlawka330Band0Box0211,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0211 valid_relativeHlawka330Band0Box0211
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (529/160 : ℝ)≤p) (hb : p≤(53/16 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,2,0],![2,1,0]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (699073747/581900000 : ℝ) (2583790557/1163800000 : ℝ) (22401/31250 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band0Box0210 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band0Box0211 p ha hb X h he ht

#print axioms solution
