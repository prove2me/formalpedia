-- Prove2me | solution 1 for Hlawka330.b3r88
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:16:24.022738+00:00
-- url     : https://prove2.me/submissions/bc26468b-edc2-46aa-820a-59d7e388cee2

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

def gridExponentsRelative559d160n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10109624503628, 10109624503631), (10219590313071, 10219590313074), (10329895853244, 10329895853247),
  (10440539568317, 10440539568320), (10551519921338, 10551519921341), (10662835393859, 10662835393862), (10774484485581, 10774484485584),
  (10886465714001, 10886465714004), (10998777614074, 10998777614077), (11111418737878, 11111418737881), (11224387654295, 11224387654298),
  (11337682948691, 11337682948694), (11451303222616, 11451303222619), (11565247093500, 11565247093503), (11679513194365, 11679513194368),
  (11794100173540, 11794100173543), (11909006694384, 11909006694387), (12024231435016, 12024231435019), (12139773088053, 12139773088056),
  (12255630360355, 12255630360358), (12371801972770, 12371801972773), (12488286659893, 12488286659896), (12605083169825, 12605083169828),
  (12722190263945, 12722190263948), (12839606716676, 12839606716679), (12957331315268, 12957331315271), (13075362859582, 13075362859585),
  (13193700161871, 13193700161874), (13312342046584, 13312342046587), (13431287350154, 13431287350157), (13550534920807, 13550534920810),
  (13670083618365, 13670083618368), (13789932314061, 13789932314064), (13910079890352, 13910079890355), (14030525240739, 14030525240742),
  (14151267269592, 14151267269595), (14272304891976, 14272304891979), (14393637033483, 14393637033486), (14515262630068, 14515262630071),
  (14637180627884, 14637180627887), (14759389983129, 14759389983132), (14881889661888, 14881889661891), (15004678639982, 15004678639985),
  (15127755902822, 15127755902825), (15251120445261, 15251120445264), (15374771271452, 15374771271455), (15498707394714, 15498707394717),
  (15622927837388, 15622927837391), (15747431630709, 15747431630712), (15872217814674, 15872217814677), (15997285437915, 15997285437918),
  (16122633557569, 16122633557572), (16248261239161, 16248261239164), (16374167556480, 16374167556483), (16500351591460, 16500351591463),
  (16626812434067, 16626812434070), (16753549182186, 16753549182189), (16880560941503, 16880560941506), (17007846825406, 17007846825409),
  (17135405954868, 17135405954871), (17263237458349, 17263237458352), (17391340471690, 17391340471693), (17519714138012, 17519714138015),
  (17648357607617, 17648357607620), (17777270037892, 17777270037895), (17906450593212, 17906450593215), (18035898444844, 18035898444847),
  (18165612770863, 18165612770866), (18295592756051, 18295592756054), (18425837591816, 18425837591819), (18556346476105, 18556346476108),
  (18687118613312, 18687118613315), (18818153214200, 18818153214203), (18949449495819, 18949449495822), (19081006681419, 19081006681422),
  (19212824000378, 19212824000381), (19344900688119, 19344900688122), (19477235986033, 19477235986036), (19609829141408, 19609829141411),
  (19742679407351, 19742679407354), (19875786042715, 19875786042718), (20009148312031, 20009148312034), (20142765485434, 20142765485437),
  (20276636838596, 20276636838599), (20410761652658, 20410761652661), (20545139214160, 20545139214163), (20679768814982, 20679768814985),
  (20814649752273, 20814649752276), (20949781328389, 20949781328392), (21085162850834, 21085162850837), (21220793632194, 21220793632197),
  (21356672990080, 21356672990083), (21492800247067, 21492800247070), (21629174730635, 21629174730638), (21765795773115, 21765795773118),
  (21902662711626, 21902662711629), (22039774888026, 22039774888029), (22177131648853, 22177131648856), (22314732345273, 22314732345276),
  (22452576333027, 22452576333030), (22590662972378, 22590662972381), (22728991628060, 22728991628063), (22867561669227, 22867561669230),
  (23006372469402, 23006372469405), (23145423406434, 23145423406437), (23284713862442, 23284713862445), (23424243223770, 23424243223773),
  (23564010880944, 23564010880947), (23704016228622, 23704016228625), (23844258665548, 23844258665551), (23984737594510, 23984737594513),
  (24125452422297, 24125452422300), (24266402559650, 24266402559653), (24407587421225, 24407587421228), (24549006425549, 24549006425552),
  (24690658994978, 24690658994981), (24832544555656, 24832544555659), (24974662537477, 24974662537480), (25117012374041, 25117012374044),
  (25259593502621, 25259593502624), (25402405364119, 25402405364122), (25545447403031, 25545447403034), (25688719067408, 25688719067411),
  (25832219808821, 25832219808824), (25975949082324, 25975949082327), (26119906346418, 26119906346421), (26264091063013, 26264091063016),
  (26408502697399, 26408502697402)
]

def supportGridRelative559d160n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative559d160n128[i.val]!⟩

theorem supportGridValidRelative559d160n128 : supportGridRelative559d160n128.Valid (559/399:ℚ) (559/399:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (1117/320 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (13728888333/62500000000 : ℝ)*signedPair X signs i (orders i 1)+
      (751151355003/5000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (76228888333/62500000000 : ℝ) ^ (1117/320 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(76228888333/62500000000:ℚ)) (y:=(2:ℚ)) (p:=(1117/320:ℚ)) ⟨76228888333, 62500000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6849462421643/5000000000000 : ℝ) ^ (1117/320 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6849462421643/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(1117/320:ℚ)) ⟨6849462421643, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (1117/320 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(9780684923/7707300000:ℚ),(13480141587/6422750000:ℚ),(727283/1000000:ℚ),(13728888333/62500000000:ℚ),(751151355003/5000000000000:ℚ)⟩
private def cap_relativeHlawka330Band3Box0880_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2500000000751/2500000000000:ℚ),(32267/20000000:ℚ),(32267/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0880_0_valid : cap_relativeHlawka330Band3Box0880_0.Valid (1117/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0880_0) (p:=(1117/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1760319593/2500000000000:ℚ)⟩,⟨(1760319593/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1760319593/2500000000000:ℚ),(1760319593/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0880_1 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2500000000751/2500000000000:ℚ),(28713/100000000:ℚ),(32267/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0880_1_valid : cap_relativeHlawka330Band3Box0880_1.Valid (1117/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0880_1) (p:=(1117/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1760319593/2500000000000:ℚ)⟩,⟨(626424429/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(626424429/10000000000000:ℚ),(1760319593/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0880_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(2500000000751/2500000000000:ℚ),(32267/20000000:ℚ),(28713/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0880_2_valid : cap_relativeHlawka330Band3Box0880_2.Valid (1117/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0880_2) (p:=(1117/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(626424429/10000000000000:ℚ)⟩,⟨(1760319593/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1760319593/2500000000000:ℚ),(626424429/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0880_3 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9998342217993/10000000000000:ℚ),(146979/50000000:ℚ),(10083/6250000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0880_3_valid : cap_relativeHlawka330Band3Box0880_3.Valid (1117/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0880_3) (p:=(1117/320:ℚ)) (caps:=![⟨(626424429/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(626424429/10000000000000:ℚ),(1760319593/2500000000000:ℚ)⟩,⟨(1760319593/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1760319593/2500000000000:ℚ),(1760319593/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0880_4 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9998342217993/10000000000000:ℚ),(10083/6250000:ℚ),(146979/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0880_4_valid : cap_relativeHlawka330Band3Box0880_4.Valid (1117/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0880_4) (p:=(1117/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(626424429/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1760319593/2500000000000:ℚ)⟩,⟨(1760319593/2500000000000:ℚ),(626424429/10000000000000:ℚ)⟩,⟨(1760319593/2500000000000:ℚ),(1760319593/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0880_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9981422971127/10000000000000:ℚ),(823749/50000000:ℚ),(80627/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0880_5_valid : cap_relativeHlawka330Band3Box0880_5.Valid (1117/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0880_5) (p:=(1117/320:ℚ)) (caps:=![⟨(1760319593/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1760319593/2500000000000:ℚ),(1760319593/2500000000000:ℚ)⟩,⟨(79146979011/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(79146979011/10000000000000:ℚ),(1760319593/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0880_6 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9981422971127/10000000000000:ℚ),(80627/50000000:ℚ),(823749/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0880_6_valid : cap_relativeHlawka330Band3Box0880_6.Valid (1117/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0880_6) (p:=(1117/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1760319593/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(79146979011/10000000000000:ℚ)⟩,⟨(1760319593/2500000000000:ℚ),(1760319593/2500000000000:ℚ)⟩,⟨(1760319593/2500000000000:ℚ),(79146979011/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0880_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2500000000751/2500000000000:ℚ),(904417/100000000:ℚ),(32267/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0880_7_valid : cap_relativeHlawka330Band3Box0880_7.Valid (1117/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0880_7) (p:=(1117/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1760319593/2500000000000:ℚ)⟩,⟨(79146979011/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(79146979011/10000000000000:ℚ),(1760319593/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0880_8 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2500000000751/2500000000000:ℚ),(32267/20000000:ℚ),(904417/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0880_8_valid : cap_relativeHlawka330Band3Box0880_8.Valid (1117/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0880_8) (p:=(1117/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(79146979011/10000000000000:ℚ)⟩,⟨(1760319593/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1760319593/2500000000000:ℚ),(79146979011/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0880_9 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9981422971127/10000000000000:ℚ),(180793/20000000:ℚ),(823749/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0880_9_valid : cap_relativeHlawka330Band3Box0880_9.Valid (1117/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0880_9) (p:=(1117/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1760319593/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(79146979011/10000000000000:ℚ)⟩,⟨(79146979011/10000000000000:ℚ),(1760319593/2500000000000:ℚ)⟩,⟨(79146979011/10000000000000:ℚ),(79146979011/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0880_10 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9981422971127/10000000000000:ℚ),(823749/50000000:ℚ),(180793/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0880_10_valid : cap_relativeHlawka330Band3Box0880_10.Valid (1117/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0880_10) (p:=(1117/320:ℚ)) (caps:=![⟨(1760319593/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1760319593/2500000000000:ℚ),(79146979011/10000000000000:ℚ)⟩,⟨(79146979011/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(79146979011/10000000000000:ℚ),(79146979011/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0880_11 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(904417/100000000:ℚ),(904417/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0880_11_valid : cap_relativeHlawka330Band3Box0880_11.Valid (1117/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0880_11) (p:=(1117/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(79146979011/10000000000000:ℚ)⟩,⟨(79146979011/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(79146979011/10000000000000:ℚ),(79146979011/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0880 : ChartReplay 128 80 12 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative559d160n128 (by decide) (559/399:ℚ) 7141891772145031168857901185425710502027660896030157611708510784362982717517199010095171381296550814107825114946536960479052592244870689370969222008128801792796160152106243629677220105363275442685059476485436280162815049280606022800123647320257065288719904459867048267252707267050200123262888228505169875526710917892242506633919461932342758224043840118725233987782239531026977036396332258243242489474124228570817251097156676685328095066329545963022664069796247187311187434514785176714698631173143816219708673712195006094718085013957135189448218144018453258763235562074565927632756462348700935044081756213493319503254316041698042092310910991164373264315068767913225475302321524838123770906727155105055954243146592420996434838835031803282957818623885855827592145396173305822394658272634265810263536855680098660303984177950318506606315074235886217810415098177493065837597166365064724200963290301766625140058535150297059297071144392249314493820509588670629139892373085058715416471233078109672092926222789308638051035029191826780612516920471356095065330053307315972824287515712454616573197109475815163206392806610095815311210980789877766725148910880017342408272510226550575914744204139564314023935857121402647622230593779384400184409810113644163448116102847599109818207106878580177959901385641232104794997968244456416112744740113930123987415900944045596570133676855542948823980104779787618966223892976532494984449816180417372539542089344767417469963597831216637233283769244081654377786094439987708968312658782686192098513922897229174105894986874977058224960215320702260316030149086597768089968464879617881191459160721788541803099328257618057121441975752424375727052710093065069869867889491407784668503943496895724306993884080213555343235472061992150670018356951793911861772599113411962063389242640470766386152655908735763480612543358066088762526648938698966622203869715775421672938930477941134724895443245003627090539755002030423814185683315653944392494842237868797581308101157982566037390455244663374168950337641991061181058514970558050848752545895654888131977759954768638041 j.val
  caps := ![cap_relativeHlawka330Band3Box0880_0,cap_relativeHlawka330Band3Box0880_1,cap_relativeHlawka330Band3Box0880_2,cap_relativeHlawka330Band3Box0880_3,cap_relativeHlawka330Band3Box0880_4,cap_relativeHlawka330Band3Box0880_5,cap_relativeHlawka330Band3Box0880_6,cap_relativeHlawka330Band3Box0880_7,cap_relativeHlawka330Band3Box0880_8,cap_relativeHlawka330Band3Box0880_9,cap_relativeHlawka330Band3Box0880_10,cap_relativeHlawka330Band3Box0880_11]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (7/60:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0880_0 : ReplayLeaf 80 12 := (decodeReplayLeaf 16 4005680999430143475046569410563931697022569687407990287680266940312169727934461525257162274803102480814103038796600583924172007814339257316243617883379997435467497090972028582861296140105831403946983696788866280344483462883594399799994647974269184 (-7408019036611900626913829/1605687500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0880_1 : ReplayLeaf 80 12 := (decodeReplayLeaf 16 4005830378581598547489194613907038161620691088208269463062874777111446778123665355068683636674642356822012633766592366553838302768096140713482855708833643481027456063184790129267899460040393348385328461453658976752888542320611568201307630008811651 (-59266361231406691442290881/12845500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0880_2 : ReplayLeaf 80 12 := (decodeReplayLeaf 16 4005931232299895734144975648668531949020065855677597688932571003335866621513465628184275586921348992045334357663292716030044567600736128224705854973224221632107886144762379035780049842054239491469316704416670212084733302899000873957670486887649540 (-14816963669584802998107579/3211375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0880_3 : ReplayLeaf 80 12 := (decodeReplayLeaf 16 4006070557335839202263468420412486546951067568960014112452560918996544966976988037402336911416610005075029454683831047647560653667302728123263461513754429044277337151765834512254089725118557287697567774291012475580460473569413104624630693268574468 (-29634957949575195720896197/6422750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0880_4 : ReplayLeaf 80 12 := (decodeReplayLeaf 16 4002674949126689171840112615978933878827836403233236193691561043357651851599880329133769186455529764474693957897276765603753565068914998881293168610798753659557968544650180284408930747344306300848521254806969404966602971784051864835343656422756608 (-14804919160552431037117421/3211375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0880_5 : ReplayLeaf 80 12 := (decodeReplayLeaf 16 4005086634503018891906802782454339005194804162961924494103590718417623292841367497307612987628961401838047801938073931871667642508679343809060208467148909767022951015015008421750324103428688740669050159155006562440863190118398036268629224406143232 (-14813839479227330378570079/3211375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0880_6 : ReplayLeaf 80 12 := (decodeReplayLeaf 16 4000618361565842306949762229807236858835240411333345465465553423230954889822811463646756880982520164569692314723994838008518787681490289059903327352790514341193620215299376072603161877547010346278571005661115628244717631463110727503492761448108288 (-29594625683383318016274441/6422750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0880_7 : ReplayLeaf 80 12 := (decodeReplayLeaf 16 4005995646361194740898994632603583323916008053082480274894736146110777339594435659279462047932219009052581618395068438024341266452331547823601284967368908245280114758811103208918866524541857059574720873149671014666069519421700611781675151379271810 (-59268807257977733360510401/12845500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0880_8 : ReplayLeaf 80 12 := (decodeReplayLeaf 16 4005442748148824361029210092412010377372590599483734697956526200695393261153549107781005227615653260475648292158895342618506515564554230450617033238538946490986468624206791568736908660016049873630318315991244490440948461481916372545463298666287368 (-59260626801040081448959283/12845500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0880_9 : ReplayLeaf 80 12 := (decodeReplayLeaf 16 4005881769177208049100151742578158267279518565171720008425448171902690921745343621269062002989855425629914813471081239183956733057909071053647444012700182295531443958780237473597241327678918059980494078125848470078548934760039870620008884285087872 (-7408390187388045673763829/1605687500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0880_10 : ReplayLeaf 80 12 := (decodeReplayLeaf 16 4001592777268709463256159696214604956251177076127330818821006109890411015295886393947388347714738819651048133980529057596822111225004529106223142623581359613967641754891329053511303798820971908537845260423313841681890120305384628442209052184281216 (-236814665019702093076953/51382000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0880_11 : ReplayLeaf 80 12 := (decodeReplayLeaf 16 4005858691596007221661312323579179169247202659816077397117538846201212268034593026031862565737928286489513006387328840145525239269982368405431373347800795633432694960506524226138329362985083821620199987382304980307207756151274820413469262494949504 (-29633390242687881454674441/6422750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0880_12 : ReplayLeaf 80 12 := (decodeReplayLeaf 16 4004171866273008472811410698831163521676404309887346221303180750967869871306472487869977196301326655814729144735586221479301928077431495984636387380337646092112302094479760560241740059736646839869959151154416371294426059222803154451959426482937984 (-59241825248224507588140717/12845500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0880_13 : ReplayLeaf 80 12 := (decodeReplayLeaf 16 4005827617606872390058033608112441428930349528762817880856929862067484463351781002613915210736274313224996790500802254057840755751668267787138809436588407178983281630253854849879878634668734821021484575414151800343605834014921145947708583172133131 (-59266321064762839799535829/12845500000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0880 : ChartTree 80 12 :=
  .split 1 true
    (.split 0 false
      (.split 2 true
        (.split 0 true
          (.split 1 false
            (.split 2 false
              (.split 1 false
                (.leaf leaf_relativeHlawka330Band3Box0880_0)
                (.split 0 true
                  (.leaf leaf_relativeHlawka330Band3Box0880_1)
                  (.split 2 false
                    (.leaf leaf_relativeHlawka330Band3Box0880_2)
                    (.leaf leaf_relativeHlawka330Band3Box0880_3))))
              (.leaf leaf_relativeHlawka330Band3Box0880_4))
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band3Box0880_5)
              (.leaf leaf_relativeHlawka330Band3Box0880_6)))
          (.leaf leaf_relativeHlawka330Band3Box0880_7))
        (.leaf leaf_relativeHlawka330Band3Box0880_8))
      (.split 2 false
        (.split 1 false
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band3Box0880_9)
            (.leaf leaf_relativeHlawka330Band3Box0880_10))
          (.leaf leaf_relativeHlawka330Band3Box0880_11))
        (.leaf leaf_relativeHlawka330Band3Box0880_12)))
    (.leaf leaf_relativeHlawka330Band3Box0880_13)

private def supportIndex_relativeHlawka330Band3Box0880 {n : ℕ} (start : ℕ) (h : start+n≤80)
    (j : Fin n) : Fin 80 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0880_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0880.support (supportIndex_relativeHlawka330Band3Box0880 0 (by decide) j)).witness).Valid supportGridRelative559d160n128 (559/399:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0880_through80 : ∀ j : Fin 16, ((model_relativeHlawka330Band3Box0880.support (supportIndex_relativeHlawka330Band3Box0880 64 (by decide) j)).witness).Valid supportGridRelative559d160n128 (559/399:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0880 : ∀ j, ((model_relativeHlawka330Band3Box0880.support j).witness).Valid supportGridRelative559d160n128 (559/399:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0880 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0880_through64 a
    rwa [hEq] at hValid
  by_cases ht80 : j.val<80
  · let a : Fin 16 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0880 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0880_through80 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0880_0_valid : leaf_relativeHlawka330Band3Box0880_0.Valid model_relativeHlawka330Band3Box0880 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0880) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka330Band3Box0880_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0880_1_valid : leaf_relativeHlawka330Band3Box0880_1.Valid model_relativeHlawka330Band3Box0880 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0880) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 0 true false) leaf_relativeHlawka330Band3Box0880_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0880_2_valid : leaf_relativeHlawka330Band3Box0880_2.Valid model_relativeHlawka330Band3Box0880 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0880) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 0 true true).bisect 2 false false) leaf_relativeHlawka330Band3Box0880_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0880_3_valid : leaf_relativeHlawka330Band3Box0880_3.Valid model_relativeHlawka330Band3Box0880 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0880) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka330Band3Box0880_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0880_4_valid : leaf_relativeHlawka330Band3Box0880_4.Valid model_relativeHlawka330Band3Box0880 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0880) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band3Box0880_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0880_5_valid : leaf_relativeHlawka330Band3Box0880_5.Valid model_relativeHlawka330Band3Box0880 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0880) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band3Box0880_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0880_6_valid : leaf_relativeHlawka330Band3Box0880_6.Valid model_relativeHlawka330Band3Box0880 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0880) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band3Box0880_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0880_7_valid : leaf_relativeHlawka330Band3Box0880_7.Valid model_relativeHlawka330Band3Box0880 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0880) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka330Band3Box0880_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0880_8_valid : leaf_relativeHlawka330Band3Box0880_8.Valid model_relativeHlawka330Band3Box0880 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0880) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band3Box0880_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0880_9_valid : leaf_relativeHlawka330Band3Box0880_9.Valid model_relativeHlawka330Band3Box0880 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0880) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true false) leaf_relativeHlawka330Band3Box0880_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0880_10_valid : leaf_relativeHlawka330Band3Box0880_10.Valid model_relativeHlawka330Band3Box0880 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0880) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka330Band3Box0880_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0880_11_valid : leaf_relativeHlawka330Band3Box0880_11.Valid model_relativeHlawka330Band3Box0880 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0880) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band3Box0880_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0880_12_valid : leaf_relativeHlawka330Band3Box0880_12.Valid model_relativeHlawka330Band3Box0880 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0880) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false true) leaf_relativeHlawka330Band3Box0880_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0880_13_valid : leaf_relativeHlawka330Band3Box0880_13.Valid model_relativeHlawka330Band3Box0880 ((tailRatioRanges (1/4:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0880) (R:=(tailRatioRanges (1/4:ℚ)).bisect 1 true true) leaf_relativeHlawka330Band3Box0880_13 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0880 : tree_relativeHlawka330Band3Box0880.Valid model_relativeHlawka330Band3Box0880 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0880_0_valid,⟨leaf_relativeHlawka330Band3Box0880_1_valid,⟨leaf_relativeHlawka330Band3Box0880_2_valid,leaf_relativeHlawka330Band3Box0880_3_valid⟩⟩⟩,leaf_relativeHlawka330Band3Box0880_4_valid⟩,⟨leaf_relativeHlawka330Band3Box0880_5_valid,leaf_relativeHlawka330Band3Box0880_6_valid⟩⟩,leaf_relativeHlawka330Band3Box0880_7_valid⟩,leaf_relativeHlawka330Band3Box0880_8_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band3Box0880_9_valid,leaf_relativeHlawka330Band3Box0880_10_valid⟩,leaf_relativeHlawka330Band3Box0880_11_valid⟩,leaf_relativeHlawka330Band3Box0880_12_valid⟩⟩,leaf_relativeHlawka330Band3Box0880_13_valid⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0880 (p : ℝ) (hpa : (1117/320 : ℝ)≤p) (hpb : p≤(559/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (9780684923/7707300000 : ℝ) (13480141587/6422750000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0880.orders model_relativeHlawka330Band3Box0880.signs := by
    simpa only [model_relativeHlawka330Band3Box0880,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0880.orders model_relativeHlawka330Band3Box0880.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0880.orders model_relativeHlawka330Band3Box0880.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0880.caps j).Valid (1117/320 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0880_0_valid
    · exact cap_relativeHlawka330Band3Box0880_1_valid
    · exact cap_relativeHlawka330Band3Box0880_2_valid
    · exact cap_relativeHlawka330Band3Box0880_3_valid
    · exact cap_relativeHlawka330Band3Box0880_4_valid
    · exact cap_relativeHlawka330Band3Box0880_5_valid
    · exact cap_relativeHlawka330Band3Box0880_6_valid
    · exact cap_relativeHlawka330Band3Box0880_7_valid
    · exact cap_relativeHlawka330Band3Box0880_8_valid
    · exact cap_relativeHlawka330Band3Box0880_9_valid
    · exact cap_relativeHlawka330Band3Box0880_10_valid
    · exact cap_relativeHlawka330Band3Box0880_11_valid
  have hExtra : model_relativeHlawka330Band3Box0880.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0880.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0880,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0880.signs i (model_relativeHlawka330Band3Box0880.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0880 p (1117/320 : ℝ) (559/160:ℚ) (559/399:ℚ) supportGridRelative559d160n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative559d160n128,support_relativeHlawka330Band3Box0880,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0880 valid_relativeHlawka330Band3Box0880
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (1117/320 : ℝ)≤p) (hb : p≤(559/160 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (9780684923/7707300000 : ℝ) (13480141587/6422750000 : ℝ) (727283/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band3Box0880 p ha hb X h he ht

#print axioms solution
