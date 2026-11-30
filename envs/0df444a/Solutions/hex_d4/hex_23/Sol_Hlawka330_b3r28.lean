-- Prove2me | solution 1 for Hlawka330.b3r28
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:12:22.992069+00:00
-- url     : https://prove2.me/submissions/f0c96f47-a982-4e0e-893b-12ab597af008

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

def gridExponentsRelative139d40n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10109863511595, 10109863511598), (10220071668478, 10220071668481), (10330622888198, 10330622888201),
  (10441515607618, 10441515607621), (10552748282526, 10552748282529), (10664319387272, 10664319387275), (10776227414403, 10776227414406),
  (10888470874314, 10888470874317), (11001048294908, 11001048294911), (11113958221262, 11113958221265), (11227199215305, 11227199215308),
  (11340769855502, 11340769855505), (11454668736545, 11454668736548), (11568894469059, 11568894469062), (11683445679304, 11683445679307),
  (11798321008895, 11798321008898), (11913519114524, 11913519114527), (12029038667690, 12029038667693), (12144878354431, 12144878354434),
  (12261036875076, 12261036875079), (12377512943984, 12377512943987), (12494305289305, 12494305289308), (12611412652740, 12611412652743),
  (12728833789309, 12728833789312), (12846567467118, 12846567467121), (12964612467143, 12964612467146), (13082967583010, 13082967583013),
  (13201631620781, 13201631620784), (13320603398752, 13320603398755), (13439881747243, 13439881747246), (13559465508409, 13559465508412),
  (13679353536037, 13679353536040), (13799544695366, 13799544695369), (13920037862895, 13920037862898), (14040831926207, 14040831926210),
  (14161925783791, 14161925783794), (14283318344867, 14283318344870), (14405008529221, 14405008529224), (14526995267034, 14526995267037),
  (14649277498726, 14649277498729), (14771854174795, 14771854174798), (14894724255660, 14894724255663), (15017886711515, 15017886711518),
  (15141340522173, 15141340522176), (15265084676927, 15265084676930), (15389118174404, 15389118174407), (15513440022426, 15513440022429),
  (15638049237876, 15638049237879), (15762944846560, 15762944846563), (15888125883080, 15888125883083), (16013591390702, 16013591390705),
  (16139340421235, 16139340421238), (16265372034901, 16265372034904), (16391685300220, 16391685300223), (16518279293889, 16518279293892),
  (16645153100666, 16645153100669), (16772305813257, 16772305813260), (16899736532204, 16899736532207), (17027444365772, 17027444365775),
  (17155428429850, 17155428429853), (17283687847837, 17283687847840), (17412221750543, 17412221750546), (17541029276087, 17541029276090),
  (17670109569798, 17670109569801), (17799461784116, 17799461784119), (17929085078498, 17929085078501), (18058978619322, 18058978619325),
  (18189141579796, 18189141579799), (18319573139869, 18319573139872), (18450272486139, 18450272486142), (18581238811767, 18581238811770),
  (18712471316391, 18712471316394), (18843969206045, 18843969206048), (18975731693069, 18975731693072), (19107757996038, 19107757996041),
  (19240047339671, 19240047339674), (19372598954762, 19372598954765), (19505412078100, 19505412078103), (19638485952389, 19638485952392),
  (19771819826181, 19771819826184), (19905412953797, 19905412953800), (20039264595261, 20039264595264), (20173374016222, 20173374016225),
  (20307740487892, 20307740487895), (20442363286973, 20442363286976), (20577241695592, 20577241695595), (20712375001236, 20712375001239),
  (20847762496685, 20847762496688), (20983403479949, 20983403479952), (21119297254207, 21119297254210), (21255443127744, 21255443127747),
  (21391840413889, 21391840413892), (21528488430958, 21528488430961), (21665386502196, 21665386502199), (21802533955714, 21802533955717),
  (21939930124439, 21939930124442), (22077574346055, 22077574346058), (22215465962947, 22215465962950), (22353604322147, 22353604322150),
  (22491988775286, 22491988775289), (22630618678533, 22630618678536), (22769493392551, 22769493392554), (22908612282441, 22908612282444),
  (23047974717697, 23047974717700), (23187580072153, 23187580072156), (23327427723934, 23327427723937), (23467517055413, 23467517055416),
  (23607847453160, 23607847453163), (23748418307895, 23748418307898), (23889229014447, 23889229014450), (24030278971707, 24030278971710),
  (24171567582581, 24171567582584), (24313094253950, 24313094253953), (24454858396627, 24454858396630), (24596859425312, 24596859425315),
  (24739096758555, 24739096758558), (24881569818709, 24881569818712), (25024278031897, 25024278031900), (25167220827964, 25167220827967),
  (25310397640446, 25310397640449), (25453807906523, 25453807906526), (25597451066990, 25597451066993), (25741326566212, 25741326566215),
  (25885433852089, 25885433852092), (26029772376024, 26029772376027), (26174341592879, 26174341592882), (26319140960948, 26319140960951),
  (26464169941915, 26464169941918)
]

def supportGridRelative139d40n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative139d40n128[i.val]!⟩

theorem supportGridValidRelative139d40n128 : supportGridRelative139d40n128.Valid (139/99:ℚ) (139/99:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (277/80 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2216310735391/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (60707202747/400000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12216310735391/10000000000000 : ℝ) ^ (277/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12216310735391/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(277/80:ℚ)) ⟨12216310735391, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6866995402033/5000000000000 : ℝ) ^ (277/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6866995402033/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(277/80:ℚ)) ⟨6866995402033, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (277/80 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(2406344963/1911300000:ℚ),(3362896347/1592750000:ℚ),(727283/1000000:ℚ),(2216310735391/10000000000000:ℚ),(60707202747/400000000000:ℚ)⟩
private def cap_relativeHlawka330Band3Box0280_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(473959/50000000:ℚ),(473959/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0280_0_valid : cap_relativeHlawka330Band3Box0280_0.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0280_0) (p:=(277/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0280_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000001853/10000000000000:ℚ),(172439/100000000:ℚ),(473959/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0280_1_valid : cap_relativeHlawka330Band3Box0280_1.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0280_1) (p:=(277/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩,⟨(746536283/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(746536283/1000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0280_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1996122609079/2000000000000:ℚ),(430849/25000000:ℚ),(947417/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0280_2_valid : cap_relativeHlawka330Band3Box0280_2.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0280_2) (p:=(277/80:ℚ)) (caps:=![⟨(746536283/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(746536283/1000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0280_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000001853/10000000000000:ℚ),(172439/100000000:ℚ),(172439/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0280_3_valid : cap_relativeHlawka330Band3Box0280_3.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0280_3) (p:=(277/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(746536283/1000000000000:ℚ)⟩,⟨(746536283/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(746536283/1000000000000:ℚ),(746536283/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0280_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(1996122609079/2000000000000:ℚ),(430849/25000000:ℚ),(31277/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0280_4_valid : cap_relativeHlawka330Band3Box0280_4.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0280_4) (p:=(277/80:ℚ)) (caps:=![⟨(746536283/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(746536283/1000000000000:ℚ),(677227461/10000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(677227461/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0280_5 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9987167410447/10000000000000:ℚ),(132247/12500000:ℚ),(156709/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0280_5_valid : cap_relativeHlawka330Band3Box0280_5.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0280_5) (p:=(277/80:ℚ)) (caps:=![⟨(746536283/1000000000000:ℚ),(677227461/10000000000000:ℚ)⟩,⟨(746536283/1000000000000:ℚ),(746536283/1000000000000:ℚ)⟩,⟨(7598133383/2500000000000:ℚ),(677227461/10000000000000:ℚ)⟩,⟨(7598133383/2500000000000:ℚ),(746536283/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0280_6 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9962220413639/10000000000000:ℚ),(597163/25000000:ℚ),(312909/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0280_6_valid : cap_relativeHlawka330Band3Box0280_6.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0280_6) (p:=(277/80:ℚ)) (caps:=![⟨(7598133383/2500000000000:ℚ),(677227461/10000000000000:ℚ)⟩,⟨(7598133383/2500000000000:ℚ),(746536283/1000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(677227461/10000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(746536283/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0280_7 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1996122609079/2000000000000:ℚ),(43087/25000000:ℚ),(430849/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0280_7_valid : cap_relativeHlawka330Band3Box0280_7.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0280_7) (p:=(277/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(746536283/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩,⟨(746536283/1000000000000:ℚ),(746536283/1000000000000:ℚ)⟩,⟨(746536283/1000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0280_8 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1996122609079/2000000000000:ℚ),(430849/25000000:ℚ),(43087/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0280_8_valid : cap_relativeHlawka330Band3Box0280_8.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0280_8) (p:=(277/80:ℚ)) (caps:=![⟨(746536283/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(746536283/1000000000000:ℚ),(746536283/1000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(746536283/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0280_9 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9961247687197/10000000000000:ℚ),(861243/50000000:ℚ),(861243/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0280_9_valid : cap_relativeHlawka330Band3Box0280_9.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0280_9) (p:=(277/80:ℚ)) (caps:=![⟨(746536283/1000000000000:ℚ),(746536283/1000000000000:ℚ)⟩,⟨(746536283/1000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(746536283/1000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0280 : ChartReplay 128 108 10 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative139d40n128 (by decide) (139/99:ℚ) 529771400046854223125588918138946725200044303953329696242721483076243519474731388482724771037481655455126531756631244685948540651197160807330371171379875189915070834445225270598791051202927265080469065633785468427295916540618535563570694798020601962816244858064651712923697184142645649029016216584821550323551640778948777398928836384059105313709705081187554972358671893151547067302803571476733340483933939390188608157652800485712300137214001432617745951919243656017261355019687988491669247508828737533489452869584460167260785232473839021446786987670333618658740180484512157643255251093232099136451752451361198222059035982291814834869527423285311212607735780966764200251243284819658393605185511437575149175657071180170880892959056663955639698179163341430209871686401731533596541685889980666357362013566545212741395114097908976106780960376110464787630650277803613228975756204442170355330504241359965676178774824928101276552433097500390200667141550171822116242850901227139498192262473079611058018170956213010853403881761918349925141033672305372710818303672249785749122485118601805679144367265852762270097734225102043738897536990390284196508509514377035978438580449991111174022101520529494330587773298803989208740640734834377638282796576935943731313319402105700806238330353717009087399279836811888523849049691632132054381591191460426502589278001693039057168312280122329417055159947094647402784256089141599313742237859268602526497484746168851666596618288657000059704219571559158830719647417045322380758043585926429835562840207556956921582624075834667604656294547054676959081325608507530059668518790132349492948081097436044635624477074770108021930620689743297553278171876464979448698007204049274846419202689707768638340952307848138993101937616835608321130398035502859098156937987112116193742489753443165459714735421739325557503489095512888513447783077939838677101554934464514496616449560600647405646410549314169189744967782038095958696206069367374374386898409093882831525486229057151178745774689981008867394605785366354403154765160716966982077684114910532559433994491532514884574144106569364724016375829301375304207887635959814664524936824563757152955851259609077489035210152431657290302982871623983049417206453649428057486804684385019745516865292143174587818739267604111995098698670240329885996678937509567810841513255172765468563235089793847329133407787257933913423075540322986456625495262411125934855741877650374726849456240054672644747252991159506755584596599010256247272705067974648550507612424281564948586565690540414043044548219597213187126643632361546839584276743014909847666930097574618863162117326052257215730866420236707560711417953538534357459989933664895002754960831655755269922143589672998785084553857577944246829302416995666621196438766633776523527315970136087257148904782755176396197924 j.val
  caps := ![cap_relativeHlawka330Band3Box0280_0,cap_relativeHlawka330Band3Box0280_1,cap_relativeHlawka330Band3Box0280_2,cap_relativeHlawka330Band3Box0280_3,cap_relativeHlawka330Band3Box0280_4,cap_relativeHlawka330Band3Box0280_5,cap_relativeHlawka330Band3Box0280_6,cap_relativeHlawka330Band3Box0280_7,cap_relativeHlawka330Band3Box0280_8,cap_relativeHlawka330Band3Box0280_9]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0280_0 : ReplayLeaf 108 10 := (decodeReplayLeaf 16 3953533870698600606685670547589155249973086107099929589863828948429436156993928551269146163197719011049104321941538632944287391006069308450197185178208791389569338424910896209958379517874096618903801635099519796066783879388036411298976593328324864 (-1813166921789657226648739/398187500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0280_1 : ReplayLeaf 108 10 := (decodeReplayLeaf 16 3951633382397504482063196622086747707259848396475236954915510332662874161438986140274563599321810452234212666309893391357534433166201721833716598892762759711506351765393858822295302449210349950032023357209481676925955485790209188715879433461416192 (-3624590684264430078075243/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0280_2 : ReplayLeaf 108 10 := (decodeReplayLeaf 16 3953546503460319291782812266204196627129948066573114311077916359446181827823092512547583348030236578464985615891846284655645647136130934134300120346694328730201631537768328672780087134813515827982225782443331334137279705570029701153378862822441219 (-1813172713164642686966971/398187500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0280_3 : ReplayLeaf 108 10 := (decodeReplayLeaf 16 3953674029236347857701608672008313103294841085569756253988647755317544777029738162961556065352881758991212681153844168586448408955913764326286649209762924625532553314565786668809428259034613831785243730307952020465140191419257004098618635384897795 (-3626462462861091568190571/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0280_4 : ReplayLeaf 108 10 := (decodeReplayLeaf 16 3952311592396736021889581109513187668594862585483585914237406005116129871433203062404905637173309028122636774169552307815273454506623157895686307316175951861640771997578407474438351508024925744523662910038008791446493151099894647119333987894018307 (-3625212779344529123029471/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0280_5 : ReplayLeaf 108 10 := (decodeReplayLeaf 16 3953620528839296798302142308412560415627587356649647986641843423923719426122053363819583150271501383369348046278224196244758978836193197111509078610605375135667701947825040745515980676436534581218619130672913716661862820726051930368294147462906115 (-3626413363879193287872501/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0280_6 : ReplayLeaf 108 10 := (decodeReplayLeaf 16 3951794743137393787629074197816881992490477572375315617124486932341033341874220539920501050516196351960448583811665165022748518026153822849877810487148575447269875082362918467435030704355199505093278410957426600903133649378073351009345336017834114 (-3624738678539735009960001/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0280_7 : ReplayLeaf 108 10 := (decodeReplayLeaf 16 3953043667450058485384234077711952739309974600949212805135556430406941095682088465432333842854132039124878838542845415963167010163433487644246397247306788764914563847006184001436326360357852279931184927040038431069568170215484908878800908532171011 (-3625884288512364406477821/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0280_8 : ReplayLeaf 108 10 := (decodeReplayLeaf 16 3952658381241108961210903123317607279866069383276706216828624208916967844129514336775091100424496954489806098737426808805779368651461076725370393830341620655561403072877857359831270233646202221642805622895880605035702976691890840524770422641246467 (-725106168510191030997723/159275000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0280_9 : ReplayLeaf 108 10 := (decodeReplayLeaf 16 3950926911477726919062484890891602484185218416584698052854212704761001529851252127084162190649544247741631558039847287549451449111685178549074247997271692384387964022456216772953838387944503248332367750193529988192674170138783381887498774902526082 (-226496415297156483230921/49773437500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0280_10 : ReplayLeaf 108 10 := (decodeReplayLeaf 16 3953859795950938917127354088133858955885298502587501268930649164725556767232166867682100455970735969928210818470708579608868116848100386284074544346162889150423141549826146417810810452618623333125194403140137912142289600789139803531372470623502464 (-906658207714078566895559/199093750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0280_11 : ReplayLeaf 108 10 := (decodeReplayLeaf 16 3952936145717328394942156301787176494078998786834157277922605264155993773542877381320082629129101665503970531102221909484842231556645528593040429843335568855026272178322680645685732046037553825441709895510239009514355845344422138269300831391621248 (-725157127789060883277723/159275000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0280_12 : ReplayLeaf 108 10 := (decodeReplayLeaf 16 3953620450698502608376975471878035452721749242387899512948063150335742096651295714729464756729791211954089069605094682831303168528232842893944532401218990249818225606227677274461683347979429491302174849892684786693772723988609563264385202015289603 (-3626413267619278055622501/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0280_13 : ReplayLeaf 108 10 := (decodeReplayLeaf 16 3953620502792364982968831985190112082434377542115698558431696560122648871296507612229208089442992900840996675482169253488040309632990311901077260570217420240560870015337571629722505238656391492598269165274124898404232323673667794143480739290267907 (-72528267108931231431967/15927500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0280_14 : ReplayLeaf 108 10 := (decodeReplayLeaf 16 3951815528588633630295271070063085625095755290253181745249337873905354279997004038852031548897444540503328716482836245279814538561401864524381279063546649462434802201380987053539129492160656829061733189521692512556838578553389361223064156996649090 (-362475776770099946763053/79637500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0280_15 : ReplayLeaf 108 10 := (decodeReplayLeaf 16 3952658381241108909919588832812889700144910824382480460260819486428625937176522458309436586995971018080886356298798573842078935124665337261552991966642923317971634843337785663088743090410404503254657743030580350277314509797639530275609858728902915 (-725106165305653033595223/159275000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0280_16 : ReplayLeaf 108 10 := (decodeReplayLeaf 16 3952658381241108182521272571970507747901974849144310322540573009109129748774660690225397582265000368340200817473653698188997954635774732796432643592008164131646544974786205241212695078752286655240397421958260381014292159259303951099181548433948931 (-72510617135325112118217/15927500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0280_17 : ReplayLeaf 108 10 := (decodeReplayLeaf 16 3951109682795209363262237839746997166415911569669484276969220057537799215455967624258381843339646895250395404728630048262759600213238544163200830388395000574369854253884430911579102500136066870186656491842181196738115820906838457662860086401441922 (-3624110327870394413024409/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0280_18 : ReplayLeaf 108 10 := (decodeReplayLeaf 16 3953963098080785483304111942350334963506663422883347960084284423670614930864976812848606163709768565136478994805052880416947140001912615664009374106356648022455724772122815765557624634996828141939845704346724509572288032438555256957238701545017472 (-362672756695539465578053/79637500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0280_19 : ReplayLeaf 108 10 := (decodeReplayLeaf 16 3953137306168364133063751247396791460325442398288383210926380256946917023751782730335087819522487980830716250002680689480949264633466216032523291926970086027007992576728212460800903893892371783555612790220215757917809888630158795619412114098270336 (-3625970097018444280049409/796375000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0280 : ChartTree 108 10 :=
  .split 2 false
    (.split 1 false
      (.leaf leaf_relativeHlawka330Band3Box0280_0)
      (.leaf leaf_relativeHlawka330Band3Box0280_1))
    (.split 1 false
      (.split 0 false
        (.split 2 true
          (.split 0 true
            (.split 1 true
              (.split 2 true
                (.leaf leaf_relativeHlawka330Band3Box0280_2)
                (.split 2 false
                  (.leaf leaf_relativeHlawka330Band3Box0280_3)
                  (.leaf leaf_relativeHlawka330Band3Box0280_4)))
              (.leaf leaf_relativeHlawka330Band3Box0280_5))
            (.leaf leaf_relativeHlawka330Band3Box0280_6))
          (.split 0 true
            (.split 1 true
              (.leaf leaf_relativeHlawka330Band3Box0280_7)
              (.leaf leaf_relativeHlawka330Band3Box0280_8))
            (.leaf leaf_relativeHlawka330Band3Box0280_9)))
        (.split 2 true
          (.leaf leaf_relativeHlawka330Band3Box0280_10)
          (.leaf leaf_relativeHlawka330Band3Box0280_11)))
      (.split 0 false
        (.split 2 true
          (.split 0 true
            (.split 1 true
              (.leaf leaf_relativeHlawka330Band3Box0280_12)
              (.leaf leaf_relativeHlawka330Band3Box0280_13))
            (.leaf leaf_relativeHlawka330Band3Box0280_14))
          (.split 0 true
            (.split 1 true
              (.leaf leaf_relativeHlawka330Band3Box0280_15)
              (.leaf leaf_relativeHlawka330Band3Box0280_16))
            (.leaf leaf_relativeHlawka330Band3Box0280_17)))
        (.split 2 true
          (.leaf leaf_relativeHlawka330Band3Box0280_18)
          (.leaf leaf_relativeHlawka330Band3Box0280_19))))

private def supportIndex_relativeHlawka330Band3Box0280 {n : ℕ} (start : ℕ) (h : start+n≤108)
    (j : Fin n) : Fin 108 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0280_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0280.support (supportIndex_relativeHlawka330Band3Box0280 0 (by decide) j)).witness).Valid supportGridRelative139d40n128 (139/99:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0280_through108 : ∀ j : Fin 44, ((model_relativeHlawka330Band3Box0280.support (supportIndex_relativeHlawka330Band3Box0280 64 (by decide) j)).witness).Valid supportGridRelative139d40n128 (139/99:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0280 : ∀ j, ((model_relativeHlawka330Band3Box0280.support j).witness).Valid supportGridRelative139d40n128 (139/99:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0280 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0280_through64 a
    rwa [hEq] at hValid
  by_cases ht108 : j.val<108
  · let a : Fin 44 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0280 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0280_through108 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0280_0_valid : leaf_relativeHlawka330Band3Box0280_0.Valid model_relativeHlawka330Band3Box0280 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0280) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka330Band3Box0280_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0280_1_valid : leaf_relativeHlawka330Band3Box0280_1.Valid model_relativeHlawka330Band3Box0280 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0280) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band3Box0280_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0280_2_valid : leaf_relativeHlawka330Band3Box0280_2.Valid model_relativeHlawka330Band3Box0280 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0280) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 true false) leaf_relativeHlawka330Band3Box0280_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0280_3_valid : leaf_relativeHlawka330Band3Box0280_3.Valid model_relativeHlawka330Band3Box0280 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0280) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 2 false false) leaf_relativeHlawka330Band3Box0280_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0280_4_valid : leaf_relativeHlawka330Band3Box0280_4.Valid model_relativeHlawka330Band3Box0280 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0280) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 2 false true) leaf_relativeHlawka330Band3Box0280_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0280_5_valid : leaf_relativeHlawka330Band3Box0280_5.Valid model_relativeHlawka330Band3Box0280 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0280) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka330Band3Box0280_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0280_6_valid : leaf_relativeHlawka330Band3Box0280_6.Valid model_relativeHlawka330Band3Box0280 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0280) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka330Band3Box0280_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0280_7_valid : leaf_relativeHlawka330Band3Box0280_7.Valid model_relativeHlawka330Band3Box0280 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true true).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0280) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true true).bisect 0 true false).bisect 1 true false) leaf_relativeHlawka330Band3Box0280_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0280_8_valid : leaf_relativeHlawka330Band3Box0280_8.Valid model_relativeHlawka330Band3Box0280 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true true).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0280) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true true).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka330Band3Box0280_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0280_9_valid : leaf_relativeHlawka330Band3Box0280_9.Valid model_relativeHlawka330Band3Box0280 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0280) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true true).bisect 0 true true) leaf_relativeHlawka330Band3Box0280_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0280_10_valid : leaf_relativeHlawka330Band3Box0280_10.Valid model_relativeHlawka330Band3Box0280 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0280) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false true).bisect 2 true false) leaf_relativeHlawka330Band3Box0280_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0280_11_valid : leaf_relativeHlawka330Band3Box0280_11.Valid model_relativeHlawka330Band3Box0280 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0280) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka330Band3Box0280_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0280_12_valid : leaf_relativeHlawka330Band3Box0280_12.Valid model_relativeHlawka330Band3Box0280 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0280) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false) leaf_relativeHlawka330Band3Box0280_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0280_13_valid : leaf_relativeHlawka330Band3Box0280_13.Valid model_relativeHlawka330Band3Box0280 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0280) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka330Band3Box0280_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0280_14_valid : leaf_relativeHlawka330Band3Box0280_14.Valid model_relativeHlawka330Band3Box0280 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0280) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka330Band3Box0280_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0280_15_valid : leaf_relativeHlawka330Band3Box0280_15.Valid model_relativeHlawka330Band3Box0280 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0280) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 0 true false).bisect 1 true false) leaf_relativeHlawka330Band3Box0280_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0280_16_valid : leaf_relativeHlawka330Band3Box0280_16.Valid model_relativeHlawka330Band3Box0280 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0280) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka330Band3Box0280_16 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0280_17_valid : leaf_relativeHlawka330Band3Box0280_17.Valid model_relativeHlawka330Band3Box0280 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0280) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 0 true true) leaf_relativeHlawka330Band3Box0280_17 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0280_18_valid : leaf_relativeHlawka330Band3Box0280_18.Valid model_relativeHlawka330Band3Box0280 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0280) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 2 true false) leaf_relativeHlawka330Band3Box0280_18 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0280_19_valid : leaf_relativeHlawka330Band3Box0280_19.Valid model_relativeHlawka330Band3Box0280 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0280) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka330Band3Box0280_19 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0280 : tree_relativeHlawka330Band3Box0280.Valid model_relativeHlawka330Band3Box0280 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨leaf_relativeHlawka330Band3Box0280_0_valid,leaf_relativeHlawka330Band3Box0280_1_valid⟩,⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0280_2_valid,⟨leaf_relativeHlawka330Band3Box0280_3_valid,leaf_relativeHlawka330Band3Box0280_4_valid⟩⟩,leaf_relativeHlawka330Band3Box0280_5_valid⟩,leaf_relativeHlawka330Band3Box0280_6_valid⟩,⟨⟨leaf_relativeHlawka330Band3Box0280_7_valid,leaf_relativeHlawka330Band3Box0280_8_valid⟩,leaf_relativeHlawka330Band3Box0280_9_valid⟩⟩,⟨leaf_relativeHlawka330Band3Box0280_10_valid,leaf_relativeHlawka330Band3Box0280_11_valid⟩⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0280_12_valid,leaf_relativeHlawka330Band3Box0280_13_valid⟩,leaf_relativeHlawka330Band3Box0280_14_valid⟩,⟨⟨leaf_relativeHlawka330Band3Box0280_15_valid,leaf_relativeHlawka330Band3Box0280_16_valid⟩,leaf_relativeHlawka330Band3Box0280_17_valid⟩⟩,⟨leaf_relativeHlawka330Band3Box0280_18_valid,leaf_relativeHlawka330Band3Box0280_19_valid⟩⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0280 (p : ℝ) (hpa : (277/80 : ℝ)≤p) (hpb : p≤(139/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (2406344963/1911300000 : ℝ) (3362896347/1592750000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0280.orders model_relativeHlawka330Band3Box0280.signs := by
    simpa only [model_relativeHlawka330Band3Box0280,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0280.orders model_relativeHlawka330Band3Box0280.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0280.orders model_relativeHlawka330Band3Box0280.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0280.caps j).Valid (277/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0280_0_valid
    · exact cap_relativeHlawka330Band3Box0280_1_valid
    · exact cap_relativeHlawka330Band3Box0280_2_valid
    · exact cap_relativeHlawka330Band3Box0280_3_valid
    · exact cap_relativeHlawka330Band3Box0280_4_valid
    · exact cap_relativeHlawka330Band3Box0280_5_valid
    · exact cap_relativeHlawka330Band3Box0280_6_valid
    · exact cap_relativeHlawka330Band3Box0280_7_valid
    · exact cap_relativeHlawka330Band3Box0280_8_valid
    · exact cap_relativeHlawka330Band3Box0280_9_valid
  have hExtra : model_relativeHlawka330Band3Box0280.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0280.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0280,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0280.signs i (model_relativeHlawka330Band3Box0280.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0280 p (277/80 : ℝ) (139/40:ℚ) (139/99:ℚ) supportGridRelative139d40n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative139d40n128,support_relativeHlawka330Band3Box0280,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0280 valid_relativeHlawka330Band3Box0280
private def cap_relativeHlawka330Band3Box0281_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000001853/10000000000000:ℚ),(473959/50000000:ℚ),(172439/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0281_3_valid : cap_relativeHlawka330Band3Box0281_3.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0281_3) (p:=(277/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(746536283/1000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(746536283/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0281_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1996122609079/2000000000000:ℚ),(947417/100000000:ℚ),(430849/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0281_4_valid : cap_relativeHlawka330Band3Box0281_4.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0281_4) (p:=(277/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(746536283/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(746536283/1000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0281 : ChartReplay 128 98 8 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative139d40n128 (by decide) (139/99:ℚ) 69842014035899926199029808110857406905622967309924118159665382756695265807853208245642370445939740725795527390513462330090471890955839328508996476764467059141966495843178393976704103140802410118179989104960098761465091284034305556378319335318023909579910400763973698598432337585602452578344572537795961184279876847677167868523356636757281628019790173035670160044187860897282841571322708937454766018043619559492884544628730663935594641345793119070302867117239994052773425814970030926717173226279190924983572451319046989430514373541377524196034065814827889140128830397636099035880039184860993688961620367637032618833025009439630179241927489240474579143444465901885608753192149386923663863819494725221948567941773315042600830695036381528099515950663573603016753945464242788744204922963793086441632293543001740259796035266673523535361699575326087930857924720890911378572931049330306363172011725659235634181807216434450475250299351645994926849813260833829905104440316553573639784122755134376005050262881774120840143828911756549409772115235403851826571134563977169207497271132390047317557382150467204940938154692793831648119805203783049465358046172284867070378521661745691731436566439252959637830097684151542311678362151898468392856379596299028000835638089818887805183385099242601236772093104459889158594520163297475168705338667224525007989462639801812060868345414188043781181796800652251712052441188720311156076614018827575591024359426867360314252174486545934999229006204071890902174643985735475014470778239362997584379581658730996209897020867605574630070543737874785983373623823374054497496579254873657777844807240529281641359676078103737199672168720403801535507971007985953479171688127072901636602493757582658171346957100337133709838473230692532009663163887968646204799834866714287932676913796435276059004461540176620896078665134976701639945877443165737922613553807311513858300373001716716326170134965524321915791594048221687174902281646121533054195408974716339464729859288611071818658775305596382758103285445811440512257609279481974612708334225235612864534457888351172354473228692930690216385181799284520429476466656630364208264910241961320534022083493744449393882438047845224643563024291735868208227637881374334382969298476341057744118169832714149040357146058174393292819477318854744263697078443562415928317863425652244221305564727607095143868841404130724941052496276586156539979476619191925395091574197406795296508935384728831163389203506508883071093021544585247022712834043870749941339477366377766279206301497131596632472947923626537312 j.val
  caps := ![cap_relativeHlawka330Band3Box0280_1,cap_relativeHlawka330Band3Box0280_3,cap_relativeHlawka330Band3Box0280_8,cap_relativeHlawka330Band3Box0281_3,cap_relativeHlawka330Band3Box0281_4,cap_relativeHlawka330Band3Box0280_0,cap_relativeHlawka330Band3Box0280_9,cap_relativeHlawka330Band3Box0280_2]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0281_0 : ReplayLeaf 98 8 := (decodeReplayLeaf 16 3952752853461217986244368822793956382887307076259577561017625439141178954284549019269745763654843732311063692421876361885293671133190682907263835374438530346329855717533638238013965086996203111394389608272732543360037821918599847221916983647289473 (-1812808772265579649704471/398187500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0281_1 : ReplayLeaf 98 8 := (decodeReplayLeaf 16 3952650775537145618884329811019325537828270887434496606498759222398788387903854547913602525629816633392930537246349324504859363397238236178093005114274160845799151383936855074065981444360347427604581362382869047016869857074211364350678975322325121 (-3625523866408348805274207/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0281_2 : ReplayLeaf 98 8 := (decodeReplayLeaf 16 3952597118858506785488661655618483317797339154128744437014529360016993907684295946849544503864896123234083346214408463767804529566189768284000187036668656172306094233376618237846442694601300494275010610593380057054946283005446262036289563784736897 (-453184333570564176858717/99546875000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0281_3 : ReplayLeaf 98 8 := (decodeReplayLeaf 16 3952634860862074232657205904390523218144694207225263415181403734377916966618424149974841177172705985802669478252256625701950900969163523031080180902677212823056891431230410604417995191286982608694728593155220457273116626391196484566358026790649985 (-7081072870584869234853/1555419921875000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0281_4 : ReplayLeaf 98 8 := (decodeReplayLeaf 16 3952560809436164482355249909659802740268829521819223294373859813093442288115491868690476328775538773940232630256073188358208637712643288418175837364275004817466856170506550207954960575461210945428283745864465855423656897580221952667198611199455361 (-3625441359130316900472501/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0281_5 : ReplayLeaf 98 8 := (decodeReplayLeaf 16 3937117531728026672888701546307204782135508347211948175014516307705311379919720161053224130611063328265515769508218574114903216288464188273306554972667635325457675248552372315474012432537150863234641687101404659178796932351915924245235432511524993 (-3611276158563399174600243/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0281_6 : ReplayLeaf 98 8 := (decodeReplayLeaf 16 3953431792774528863343919699684821131479492703160478095121824593768297242809652597149766283850285754763394996459096854788730078843845360655977990297148865390683358958215919669605813873920712542414011238990575187907539145191586363944971063005921538 (-3626240294426623307049207/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0281_7 : ReplayLeaf 98 8 := (decodeReplayLeaf 16 3953063671493357174854787751102318199837823140185872796654309717002087975769543918001902626581455080707603648040442129138871865708599585618219612657798227941518521608013241320478145745617993897096755849598984334562155861809021825323391467574116610 (-3625902583813792957422501/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0281_8 : ReplayLeaf 98 8 := (decodeReplayLeaf 16 3953291139345084483804513853944277567659682423606657059152843210396466157531159233009770705906213912023627776108036397677777323954011528923228847042134944405877491670347867392289517552467424623889544183759583949837868977800903928229291577060212998 (-3626111252384517631702821/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0281_9 : ReplayLeaf 98 8 := (decodeReplayLeaf 16 3953223938262128776761402844352873402086572083647783979333159005906239223254569174047615561236802866277604783068552741860500306195480302690793245696829597087092650484337111792653163314963217240991015570070905483644599705973699671923351662373748998 (-725209914143621927052723/159275000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0281_10 : ReplayLeaf 98 8 := (decodeReplayLeaf 16 3952851571331142306706722265671333388282442850410376892181850910924220011980451308201270956631430986102111685970432445856901927248238987062690375473928251612621300712741327898193984408245273633787467400831035400921431188328960013406952658083365122 (-3625708049787707174210001/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0281_11 : ReplayLeaf 98 8 := (decodeReplayLeaf 16 3952423802577114621542744216834025732624142418112084997113855358776608852558960275503616337985964264437465788914873322906347829249309070918624240257490946452732155462537759778997382017739175577077631975700623780406421274556485512679042100342345859 (-725063136781803551776659/159275000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0281_12 : ReplayLeaf 98 8 := (decodeReplayLeaf 16 3952731260555105035897490002565741174486643441012488686608744203734482071031965171037659506948612930002704912261360890966887948003873492372913711288737569307791971358621400164115123476612380086202136118826579160883731163319460134399491178958012678 (-453199713927646792969893/99546875000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0281_13 : ReplayLeaf 98 8 := (decodeReplayLeaf 16 3952633558515504904788811418344307399550415789132002466950980563545673855741618971819282313494877883540504011585987650982449473568024332107521058579147128530994787008600831336538244115773096114347451695292583334504588286334179925429548180444922118 (-906377022758810306467911/199093750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0281_14 : ReplayLeaf 98 8 := (decodeReplayLeaf 16 3950510811748956664863167082049732650654519997666021364674835717246532032416494355050915189142589449923338879542487178600060481608734179752141576562946584869300402976903032001007444465358068370153326073411755041488664491191217977439578471426277639 (-3623561023745567892836037/796375000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0281 : ChartTree 98 8 :=
  .split 0 false
    (.split 2 true
      (.split 1 true
        (.split 1 false
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band3Box0281_0)
            (.leaf leaf_relativeHlawka330Band3Box0281_1))
          (.leaf leaf_relativeHlawka330Band3Box0281_2))
        (.split 2 false
          (.leaf leaf_relativeHlawka330Band3Box0281_3)
          (.leaf leaf_relativeHlawka330Band3Box0281_4)))
      (.leaf leaf_relativeHlawka330Band3Box0281_5))
    (.split 2 true
      (.split 1 true
        (.split 0 true
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band3Box0281_6)
            (.leaf leaf_relativeHlawka330Band3Box0281_7))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band3Box0281_8)
            (.leaf leaf_relativeHlawka330Band3Box0281_9)))
        (.split 0 true
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band3Box0281_10)
            (.leaf leaf_relativeHlawka330Band3Box0281_11))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band3Box0281_12)
            (.leaf leaf_relativeHlawka330Band3Box0281_13))))
      (.leaf leaf_relativeHlawka330Band3Box0281_14))

private def supportIndex_relativeHlawka330Band3Box0281 {n : ℕ} (start : ℕ) (h : start+n≤98)
    (j : Fin n) : Fin 98 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0281_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0281.support (supportIndex_relativeHlawka330Band3Box0281 0 (by decide) j)).witness).Valid supportGridRelative139d40n128 (139/99:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0281_through98 : ∀ j : Fin 34, ((model_relativeHlawka330Band3Box0281.support (supportIndex_relativeHlawka330Band3Box0281 64 (by decide) j)).witness).Valid supportGridRelative139d40n128 (139/99:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0281 : ∀ j, ((model_relativeHlawka330Band3Box0281.support j).witness).Valid supportGridRelative139d40n128 (139/99:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0281 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0281_through64 a
    rwa [hEq] at hValid
  by_cases ht98 : j.val<98
  · let a : Fin 34 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0281 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0281_through98 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0281_0_valid : leaf_relativeHlawka330Band3Box0281_0.Valid model_relativeHlawka330Band3Box0281 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0281) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band3Box0281_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0281_1_valid : leaf_relativeHlawka330Band3Box0281_1.Valid model_relativeHlawka330Band3Box0281 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0281) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band3Box0281_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0281_2_valid : leaf_relativeHlawka330Band3Box0281_2.Valid model_relativeHlawka330Band3Box0281 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0281) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 1 false true) leaf_relativeHlawka330Band3Box0281_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0281_3_valid : leaf_relativeHlawka330Band3Box0281_3.Valid model_relativeHlawka330Band3Box0281 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0281) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 2 false false) leaf_relativeHlawka330Band3Box0281_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0281_4_valid : leaf_relativeHlawka330Band3Box0281_4.Valid model_relativeHlawka330Band3Box0281 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0281) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 2 false true) leaf_relativeHlawka330Band3Box0281_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0281_5_valid : leaf_relativeHlawka330Band3Box0281_5.Valid model_relativeHlawka330Band3Box0281 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0281) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band3Box0281_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0281_6_valid : leaf_relativeHlawka330Band3Box0281_6.Valid model_relativeHlawka330Band3Box0281 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0281) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false) leaf_relativeHlawka330Band3Box0281_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0281_7_valid : leaf_relativeHlawka330Band3Box0281_7.Valid model_relativeHlawka330Band3Box0281 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0281) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka330Band3Box0281_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0281_8_valid : leaf_relativeHlawka330Band3Box0281_8.Valid model_relativeHlawka330Band3Box0281 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0281) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false) leaf_relativeHlawka330Band3Box0281_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0281_9_valid : leaf_relativeHlawka330Band3Box0281_9.Valid model_relativeHlawka330Band3Box0281 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0281) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka330Band3Box0281_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0281_10_valid : leaf_relativeHlawka330Band3Box0281_10.Valid model_relativeHlawka330Band3Box0281 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0281) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 2 false false) leaf_relativeHlawka330Band3Box0281_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0281_11_valid : leaf_relativeHlawka330Band3Box0281_11.Valid model_relativeHlawka330Band3Box0281 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0281) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka330Band3Box0281_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0281_12_valid : leaf_relativeHlawka330Band3Box0281_12.Valid model_relativeHlawka330Band3Box0281 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0281) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 true true).bisect 2 false false) leaf_relativeHlawka330Band3Box0281_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0281_13_valid : leaf_relativeHlawka330Band3Box0281_13.Valid model_relativeHlawka330Band3Box0281 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0281) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka330Band3Box0281_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0281_14_valid : leaf_relativeHlawka330Band3Box0281_14.Valid model_relativeHlawka330Band3Box0281 (((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0281) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka330Band3Box0281_14 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0281 : tree_relativeHlawka330Band3Box0281.Valid model_relativeHlawka330Band3Box0281 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0281_0_valid,leaf_relativeHlawka330Band3Box0281_1_valid⟩,leaf_relativeHlawka330Band3Box0281_2_valid⟩,⟨leaf_relativeHlawka330Band3Box0281_3_valid,leaf_relativeHlawka330Band3Box0281_4_valid⟩⟩,leaf_relativeHlawka330Band3Box0281_5_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0281_6_valid,leaf_relativeHlawka330Band3Box0281_7_valid⟩,⟨leaf_relativeHlawka330Band3Box0281_8_valid,leaf_relativeHlawka330Band3Box0281_9_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band3Box0281_10_valid,leaf_relativeHlawka330Band3Box0281_11_valid⟩,⟨leaf_relativeHlawka330Band3Box0281_12_valid,leaf_relativeHlawka330Band3Box0281_13_valid⟩⟩⟩,leaf_relativeHlawka330Band3Box0281_14_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0281 (p : ℝ) (hpa : (277/80 : ℝ)≤p) (hpb : p≤(139/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (2406344963/1911300000 : ℝ) (3362896347/1592750000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0281.orders model_relativeHlawka330Band3Box0281.signs := by
    simpa only [model_relativeHlawka330Band3Box0281,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0281.orders model_relativeHlawka330Band3Box0281.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0281.orders model_relativeHlawka330Band3Box0281.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0281.caps j).Valid (277/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0280_1_valid
    · exact cap_relativeHlawka330Band3Box0280_3_valid
    · exact cap_relativeHlawka330Band3Box0280_8_valid
    · exact cap_relativeHlawka330Band3Box0281_3_valid
    · exact cap_relativeHlawka330Band3Box0281_4_valid
    · exact cap_relativeHlawka330Band3Box0280_0_valid
    · exact cap_relativeHlawka330Band3Box0280_9_valid
    · exact cap_relativeHlawka330Band3Box0280_2_valid
  have hExtra : model_relativeHlawka330Band3Box0281.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0281.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0281,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0281.signs i (model_relativeHlawka330Band3Box0281.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0281 p (277/80 : ℝ) (139/40:ℚ) (139/99:ℚ) supportGridRelative139d40n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative139d40n128,support_relativeHlawka330Band3Box0281,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0281 valid_relativeHlawka330Band3Box0281
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (277/80 : ℝ)≤p) (hb : p≤(139/40 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,2,0],![2,0,1]]]
    let E : Fin 2 → Prop := ![((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (2406344963/1911300000 : ℝ) (3362896347/1592750000 : ℝ) (727283/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band3Box0280 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band3Box0281 p ha hb X h he ht

#print axioms solution
