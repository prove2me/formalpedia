-- Prove2me | solution 1 for Hlawka330.b3r13
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T02:57:53.564421+00:00
-- url     : https://prove2.me/submissions/7290142e-ada6-496d-a8e8-dd6f88a6cba0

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

def gridExponentsRelative139d40n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10220071668478, 10220071668481), (10441515607618, 10441515607621), (10664319387272, 10664319387275),
  (10888470874314, 10888470874317), (11113958221262, 11113958221265), (11340769855502, 11340769855505), (11568894469059, 11568894469062),
  (11798321008895, 11798321008898), (12029038667690, 12029038667693), (12261036875076, 12261036875079), (12494305289305, 12494305289308),
  (12728833789309, 12728833789312), (12964612467143, 12964612467146), (13201631620781, 13201631620784), (13439881747243, 13439881747246),
  (13679353536037, 13679353536040), (13920037862895, 13920037862898), (14161925783791, 14161925783794), (14405008529221, 14405008529224),
  (14649277498726, 14649277498729), (14894724255660, 14894724255663), (15141340522173, 15141340522176), (15389118174404, 15389118174407),
  (15638049237876, 15638049237879), (15888125883080, 15888125883083), (16139340421235, 16139340421238), (16391685300220, 16391685300223),
  (16645153100666, 16645153100669), (16899736532204, 16899736532207), (17155428429850, 17155428429853), (17412221750543, 17412221750546),
  (17670109569798, 17670109569801), (17929085078498, 17929085078501), (18189141579796, 18189141579799), (18450272486139, 18450272486142),
  (18712471316391, 18712471316394), (18975731693069, 18975731693072), (19240047339671, 19240047339674), (19505412078100, 19505412078103),
  (19771819826181, 19771819826184), (20039264595261, 20039264595264), (20307740487892, 20307740487895), (20577241695592, 20577241695595),
  (20847762496685, 20847762496688), (21119297254207, 21119297254210), (21391840413889, 21391840413892), (21665386502196, 21665386502199),
  (21939930124439, 21939930124442), (22215465962947, 22215465962950), (22491988775286, 22491988775289), (22769493392551, 22769493392554),
  (23047974717697, 23047974717700), (23327427723934, 23327427723937), (23607847453160, 23607847453163), (23889229014447, 23889229014450),
  (24171567582581, 24171567582584), (24454858396627, 24454858396630), (24739096758555, 24739096758558), (25024278031897, 25024278031900),
  (25310397640446, 25310397640449), (25597451066990, 25597451066993), (25885433852089, 25885433852092), (26174341592879, 26174341592882),
  (26464169941915, 26464169941918)
]

def supportGridRelative139d40n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative139d40n64[i.val]!⟩

theorem supportGridValidRelative139d40n64 : supportGridRelative139d40n64.Valid (139/99:ℚ) (139/99:ℚ) := by
  decide +kernel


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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (69/20 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (222517462171/1000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (381153453621/2500000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (1222517462171/1000000000000 : ℝ) ^ (69/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1222517462171/1000000000000:ℚ)) (y:=(2:ℚ)) (p:=(69/20:ℚ)) ⟨1222517462171, 1000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6874894218097/5000000000000 : ℝ) ^ (69/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6874894218097/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(69/20:ℚ)) ⟨6874894218097, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (69/20 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(125451/100000:ℚ),(529257/250000:ℚ),(727283/1000000:ℚ),(222517462171/1000000000000:ℚ),(381153453621/2500000000000:ℚ)⟩
private def cap_relativeHlawka330Band3Box0130_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000001163/5000000000000:ℚ),(8881/5000000:ℚ),(967937/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0130_0_valid : cap_relativeHlawka330Band3Box0130_0.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0130_0) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0130_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000001163/5000000000000:ℚ),(8881/5000000:ℚ),(8881/5000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0130_1_valid : cap_relativeHlawka330Band3Box0130_1.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0130_1) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0130_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4990121045981/5000000000000:ℚ),(1758253/100000000:ℚ),(44381/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0130_2_valid : cap_relativeHlawka330Band3Box0130_2.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0130_2) (p:=(69/20:ℚ)) (caps:=![⟨(3830977041/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0130_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4990121045981/5000000000000:ℚ),(1758253/100000000:ℚ),(967413/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0130_3_valid : cap_relativeHlawka330Band3Box0130_3.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0130_3) (p:=(69/20:ℚ)) (caps:=![⟨(3830977041/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0130_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000001163/5000000000000:ℚ),(967937/100000000:ℚ),(8881/5000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0130_4_valid : cap_relativeHlawka330Band3Box0130_4.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0130_4) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0130_5 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4990121045981/5000000000000:ℚ),(44381/25000000:ℚ),(1758253/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0130_5_valid : cap_relativeHlawka330Band3Box0130_5.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0130_5) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0130_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9960506778503/10000000000000:ℚ),(1757301/100000000:ℚ),(1757301/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0130_6_valid : cap_relativeHlawka330Band3Box0130_6.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0130_6) (p:=(69/20:ℚ)) (caps:=![⟨(3830977041/5000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0130_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4990121045981/5000000000000:ℚ),(967413/100000000:ℚ),(1758253/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0130_7_valid : cap_relativeHlawka330Band3Box0130_7.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0130_7) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0130_8 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2000000000537/2000000000000:ℚ),(16257/50000000:ℚ),(8881/5000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0130_8_valid : cap_relativeHlawka330Band3Box0130_8.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0130_8) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(175277459/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(175277459/2500000000000:ℚ),(3830977041/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0130_9 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(1/8:ℚ),(3/16:ℚ)⟩,⟨(4988695873921/5000000000000:ℚ),(540951/50000000:ℚ),(540951/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0130_9_valid : cap_relativeHlawka330Band3Box0130_9.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0130_9) (p:=(69/20:ℚ)) (caps:=![⟨(3830977041/5000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(31035188579/10000000000000:ℚ)⟩,⟨(31035188579/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(31035188579/10000000000000:ℚ),(31035188579/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0130_10 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(1999637235537/2000000000000:ℚ),(161363/50000000:ℚ),(32513/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0130_10_valid : cap_relativeHlawka330Band3Box0130_10.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0130_10) (p:=(69/20:ℚ)) (caps:=![⟨(175277459/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(175277459/2500000000000:ℚ),(175277459/2500000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(175277459/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0130_11 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(2000000000537/2000000000000:ℚ),(16257/50000000:ℚ),(16257/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0130_11_valid : cap_relativeHlawka330Band3Box0130_11.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0130_11) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(175277459/2500000000000:ℚ)⟩,⟨(175277459/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(175277459/2500000000000:ℚ),(175277459/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0130_12 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9996372545251/10000000000000:ℚ),(32271/10000000:ℚ),(32271/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0130_12_valid : cap_relativeHlawka330Band3Box0130_12.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0130_12) (p:=(69/20:ℚ)) (caps:=![⟨(175277459/2500000000000:ℚ),(175277459/2500000000000:ℚ)⟩,⟨(175277459/2500000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(175277459/2500000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0130_13 : RectangleCap := ⟨⟨(1/8:ℚ),(5/32:ℚ),(1/8:ℚ),(5/32:ℚ)⟩,⟨(4991934348921/5000000000000:ℚ),(102853/12500000:ℚ),(102853/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0130_13_valid : cap_relativeHlawka330Band3Box0130_13.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0130_13) (p:=(69/20:ℚ)) (caps:=![⟨(3830977041/5000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(16545469287/10000000000000:ℚ)⟩,⟨(16545469287/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(16545469287/10000000000000:ℚ),(16545469287/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0130_14 : RectangleCap := ⟨⟨(1/8:ℚ),(5/32:ℚ),(5/32:ℚ),(3/16:ℚ)⟩,⟨(9975778985117/10000000000000:ℚ),(411153/50000000:ℚ),(67049/5000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0130_14_valid : cap_relativeHlawka330Band3Box0130_14.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0130_14) (p:=(69/20:ℚ)) (caps:=![⟨(3830977041/5000000000000:ℚ),(16545469287/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(31035188579/10000000000000:ℚ)⟩,⟨(16545469287/10000000000000:ℚ),(16545469287/10000000000000:ℚ)⟩,⟨(16545469287/10000000000000:ℚ),(31035188579/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0130_15 : RectangleCap := ⟨⟨(5/32:ℚ),(3/16:ℚ),(1/8:ℚ),(3/16:ℚ)⟩,⟨(9972542535117/10000000000000:ℚ),(67049/5000000:ℚ),(540611/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0130_15_valid : cap_relativeHlawka330Band3Box0130_15.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0130_15) (p:=(69/20:ℚ)) (caps:=![⟨(16545469287/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(16545469287/10000000000000:ℚ),(31035188579/10000000000000:ℚ)⟩,⟨(31035188579/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(31035188579/10000000000000:ℚ),(31035188579/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0130_16 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(1999637235537/2000000000000:ℚ),(32513/100000000:ℚ),(161363/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0130_16_valid : cap_relativeHlawka330Band3Box0130_16.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0130_16) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(175277459/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(175277459/2500000000000:ℚ),(175277459/2500000000000:ℚ)⟩,⟨(175277459/2500000000000:ℚ),(3830977041/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0130_17 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4999093091007/5000000000000:ℚ),(161363/50000000:ℚ),(177611/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0130_17_valid : cap_relativeHlawka330Band3Box0130_17.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0130_17) (p:=(69/20:ℚ)) (caps:=![⟨(175277459/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(175277459/2500000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0130_18 : RectangleCap := ⟨⟨(1/16:ℚ),(3/32:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4998574917039/5000000000000:ℚ),(24793/12500000:ℚ),(32271/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0130_18_valid : cap_relativeHlawka330Band3Box0130_18.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0130_18) (p:=(69/20:ℚ)) (caps:=![⟨(175277459/2500000000000:ℚ),(175277459/2500000000000:ℚ)⟩,⟨(175277459/2500000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(141994299/500000000000:ℚ),(175277459/2500000000000:ℚ)⟩,⟨(141994299/500000000000:ℚ),(3830977041/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0130_19 : RectangleCap := ⟨⟨(1/16:ℚ),(3/32:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(4998963560789/5000000000000:ℚ),(24793/12500000:ℚ),(24793/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0130_19_valid : cap_relativeHlawka330Band3Box0130_19.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0130_19) (p:=(69/20:ℚ)) (caps:=![⟨(175277459/2500000000000:ℚ),(175277459/2500000000000:ℚ)⟩,⟨(175277459/2500000000000:ℚ),(141994299/500000000000:ℚ)⟩,⟨(141994299/500000000000:ℚ),(175277459/2500000000000:ℚ)⟩,⟨(141994299/500000000000:ℚ),(141994299/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0130_20 : RectangleCap := ⟨⟨(3/32:ℚ),(1/8:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(4997797728507/5000000000000:ℚ),(17883/4000000:ℚ),(99157/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0130_20_valid : cap_relativeHlawka330Band3Box0130_20.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0130_20) (p:=(69/20:ℚ)) (caps:=![⟨(141994299/500000000000:ℚ),(175277459/2500000000000:ℚ)⟩,⟨(141994299/500000000000:ℚ),(141994299/500000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(175277459/2500000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(141994299/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0130_21 : RectangleCap := ⟨⟨(1/8:ℚ),(9/64:ℚ),(1/8:ℚ),(5/32:ℚ)⟩,⟨(3994103134303/4000000000000:ℚ),(711693/100000000:ℚ),(102853/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0130_21_valid : cap_relativeHlawka330Band3Box0130_21.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0130_21) (p:=(69/20:ℚ)) (caps:=![⟨(3830977041/5000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(16545469287/10000000000000:ℚ)⟩,⟨(11503122569/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(11503122569/10000000000000:ℚ),(16545469287/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0130_22 : RectangleCap := ⟨⟨(9/64:ℚ),(5/32:ℚ),(1/8:ℚ),(9/64:ℚ)⟩,⟨(1996704768089/2000000000000:ℚ),(466977/50000000:ℚ),(1423/200000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0130_22_valid : cap_relativeHlawka330Band3Box0130_22.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0130_22) (p:=(69/20:ℚ)) (caps:=![⟨(11503122569/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(11503122569/10000000000000:ℚ),(11503122569/10000000000000:ℚ)⟩,⟨(16545469287/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(16545469287/10000000000000:ℚ),(11503122569/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0130_23 : RectangleCap := ⟨⟨(3/32:ℚ),(1/8:ℚ),(1/16:ℚ),(5/64:ℚ)⟩,⟨(2498973175191/2500000000000:ℚ),(17883/4000000:ℚ),(30151/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0130_23_valid : cap_relativeHlawka330Band3Box0130_23.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0130_23) (p:=(69/20:ℚ)) (caps:=![⟨(141994299/500000000000:ℚ),(175277459/2500000000000:ℚ)⟩,⟨(141994299/500000000000:ℚ),(756999529/5000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(175277459/2500000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(756999529/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0130_24 : RectangleCap := ⟨⟨(9/64:ℚ),(5/32:ℚ),(9/64:ℚ),(5/32:ℚ)⟩,⟨(2495100681021/2500000000000:ℚ),(9337/1000000:ℚ),(9337/1000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0130_24_valid : cap_relativeHlawka330Band3Box0130_24.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0130_24) (p:=(69/20:ℚ)) (caps:=![⟨(11503122569/10000000000000:ℚ),(11503122569/10000000000000:ℚ)⟩,⟨(11503122569/10000000000000:ℚ),(16545469287/10000000000000:ℚ)⟩,⟨(16545469287/10000000000000:ℚ),(11503122569/10000000000000:ℚ)⟩,⟨(16545469287/10000000000000:ℚ),(16545469287/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0130_25 : RectangleCap := ⟨⟨(1/16:ℚ),(5/64:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(312444512979/312500000000:ℚ),(150777/100000000:ℚ),(24793/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0130_25_valid : cap_relativeHlawka330Band3Box0130_25.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0130_25) (p:=(69/20:ℚ)) (caps:=![⟨(175277459/2500000000000:ℚ),(175277459/2500000000000:ℚ)⟩,⟨(175277459/2500000000000:ℚ),(141994299/500000000000:ℚ)⟩,⟨(756999529/5000000000000:ℚ),(175277459/2500000000000:ℚ)⟩,⟨(756999529/5000000000000:ℚ),(141994299/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0130_26 : RectangleCap := ⟨⟨(3/32:ℚ),(7/64:ℚ),(5/64:ℚ),(3/32:ℚ)⟩,⟨(499793748159/500000000000:ℚ),(369701/100000000:ℚ),(122937/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0130_26_valid : cap_relativeHlawka330Band3Box0130_26.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0130_26) (p:=(69/20:ℚ)) (caps:=![⟨(141994299/500000000000:ℚ),(756999529/5000000000000:ℚ)⟩,⟨(141994299/500000000000:ℚ),(141994299/500000000000:ℚ)⟩,⟨(4833562381/10000000000000:ℚ),(756999529/5000000000000:ℚ)⟩,⟨(4833562381/10000000000000:ℚ),(141994299/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0130_27 : RectangleCap := ⟨⟨(7/64:ℚ),(1/8:ℚ),(5/64:ℚ),(3/32:ℚ)⟩,⟨(9994183238437/10000000000000:ℚ),(262199/50000000:ℚ),(245839/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0130_27_valid : cap_relativeHlawka330Band3Box0130_27.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0130_27) (p:=(69/20:ℚ)) (caps:=![⟨(4833562381/10000000000000:ℚ),(756999529/5000000000000:ℚ)⟩,⟨(4833562381/10000000000000:ℚ),(141994299/500000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(756999529/5000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(141994299/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0130_28 : RectangleCap := ⟨⟨(5/64:ℚ),(3/32:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(9997481249703/10000000000000:ℚ),(245911/100000000:ℚ),(198333/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0130_28_valid : cap_relativeHlawka330Band3Box0130_28.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0130_28) (p:=(69/20:ℚ)) (caps:=![⟨(756999529/5000000000000:ℚ),(175277459/2500000000000:ℚ)⟩,⟨(756999529/5000000000000:ℚ),(141994299/500000000000:ℚ)⟩,⟨(141994299/500000000000:ℚ),(175277459/2500000000000:ℚ)⟩,⟨(141994299/500000000000:ℚ),(141994299/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0130_29 : RectangleCap := ⟨⟨(3/32:ℚ),(1/8:ℚ),(5/64:ℚ),(3/32:ℚ)⟩,⟨(1999029963261/2000000000000:ℚ),(8941/2000000:ℚ),(122937/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0130_29_valid : cap_relativeHlawka330Band3Box0130_29.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0130_29) (p:=(69/20:ℚ)) (caps:=![⟨(141994299/500000000000:ℚ),(756999529/5000000000000:ℚ)⟩,⟨(141994299/500000000000:ℚ),(141994299/500000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(756999529/5000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(141994299/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0130_30 : RectangleCap := ⟨⟨(1/16:ℚ),(3/32:ℚ),(3/32:ℚ),(1/8:ℚ)⟩,⟨(4997797728507/5000000000000:ℚ),(99157/50000000:ℚ),(17883/4000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0130_30_valid : cap_relativeHlawka330Band3Box0130_30.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0130_30) (p:=(69/20:ℚ)) (caps:=![⟨(175277459/2500000000000:ℚ),(141994299/500000000000:ℚ)⟩,⟨(175277459/2500000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(141994299/500000000000:ℚ),(141994299/500000000000:ℚ)⟩,⟨(141994299/500000000000:ℚ),(3830977041/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0130_31 : RectangleCap := ⟨⟨(3/32:ℚ),(1/8:ℚ),(3/32:ℚ),(1/8:ℚ)⟩,⟨(9993264599081/10000000000000:ℚ),(447007/100000000:ℚ),(447007/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0130_31_valid : cap_relativeHlawka330Band3Box0130_31.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0130_31) (p:=(69/20:ℚ)) (caps:=![⟨(141994299/500000000000:ℚ),(141994299/500000000000:ℚ)⟩,⟨(141994299/500000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(141994299/500000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0130_32 : RectangleCap := ⟨⟨(3/32:ℚ),(7/64:ℚ),(3/32:ℚ),(7/64:ℚ)⟩,⟨(4997357370781/5000000000000:ℚ),(184833/50000000:ℚ),(184833/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0130_32_valid : cap_relativeHlawka330Band3Box0130_32.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0130_32) (p:=(69/20:ℚ)) (caps:=![⟨(141994299/500000000000:ℚ),(141994299/500000000000:ℚ)⟩,⟨(141994299/500000000000:ℚ),(4833562381/10000000000000:ℚ)⟩,⟨(4833562381/10000000000000:ℚ),(141994299/500000000000:ℚ)⟩,⟨(4833562381/10000000000000:ℚ),(4833562381/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0130_33 : RectangleCap := ⟨⟨(7/64:ℚ),(1/8:ℚ),(3/32:ℚ),(7/64:ℚ)⟩,⟨(19986046767499/20000000000000:ℚ),(524349/100000000:ℚ),(184807/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0130_33_valid : cap_relativeHlawka330Band3Box0130_33.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0130_33) (p:=(69/20:ℚ)) (caps:=![⟨(4833562381/10000000000000:ℚ),(141994299/500000000000:ℚ)⟩,⟨(4833562381/10000000000000:ℚ),(4833562381/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(141994299/500000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(4833562381/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0130_34 : RectangleCap := ⟨⟨(3/32:ℚ),(1/8:ℚ),(7/64:ℚ),(1/8:ℚ)⟩,⟨(3996919366329/4000000000000:ℚ),(13967/3125000:ℚ),(524349/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0130_34_valid : cap_relativeHlawka330Band3Box0130_34.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0130_34) (p:=(69/20:ℚ)) (caps:=![⟨(141994299/500000000000:ℚ),(4833562381/10000000000000:ℚ)⟩,⟨(141994299/500000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(4833562381/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0130_35 : RectangleCap := ⟨⟨(3/32:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(1249352286033/1250000000000:ℚ),(17883/4000000:ℚ),(322661/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0130_35_valid : cap_relativeHlawka330Band3Box0130_35.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0130_35) (p:=(69/20:ℚ)) (caps:=![⟨(141994299/500000000000:ℚ),(175277459/2500000000000:ℚ)⟩,⟨(141994299/500000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(175277459/2500000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0130_36 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(3/16:ℚ),(1/4:ℚ)⟩,⟨(9952086603867/10000000000000:ℚ),(216023/20000000:ℚ),(2432701/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0130_36_valid : cap_relativeHlawka330Band3Box0130_36.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0130_36) (p:=(69/20:ℚ)) (caps:=![⟨(3830977041/5000000000000:ℚ),(31035188579/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(31035188579/10000000000000:ℚ),(31035188579/10000000000000:ℚ)⟩,⟨(31035188579/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0130_37 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9943657966367/10000000000000:ℚ),(2432701/100000000:ℚ),(877203/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0130_37_valid : cap_relativeHlawka330Band3Box0130_37.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0130_37) (p:=(69/20:ℚ)) (caps:=![⟨(31035188579/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(31035188579/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0130_38 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(2000000000537/2000000000000:ℚ),(8881/5000000:ℚ),(16257/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0130_38_valid : cap_relativeHlawka330Band3Box0130_38.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0130_38) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(175277459/2500000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(175277459/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0130_39 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9988689142551/10000000000000:ℚ),(1082489/100000000:ℚ),(32497/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0130_39_valid : cap_relativeHlawka330Band3Box0130_39.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0130_39) (p:=(69/20:ℚ)) (caps:=![⟨(3830977041/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(175277459/2500000000000:ℚ)⟩,⟨(31035188579/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31035188579/10000000000000:ℚ),(175277459/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0130_40 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(156044952551/156250000000:ℚ),(270609/25000000:ℚ),(322551/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0130_40_valid : cap_relativeHlawka330Band3Box0130_40.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0130_40) (p:=(69/20:ℚ)) (caps:=![⟨(3830977041/5000000000000:ℚ),(175277459/2500000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(31035188579/10000000000000:ℚ),(175277459/2500000000000:ℚ)⟩,⟨(31035188579/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0130_41 : RectangleCap := ⟨⟨(1/8:ℚ),(5/32:ℚ),(1/8:ℚ),(3/16:ℚ)⟩,⟨(4990315111421/5000000000000:ℚ),(102853/12500000:ℚ),(540951/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0130_41_valid : cap_relativeHlawka330Band3Box0130_41.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0130_41) (p:=(69/20:ℚ)) (caps:=![⟨(3830977041/5000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(31035188579/10000000000000:ℚ)⟩,⟨(16545469287/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(16545469287/10000000000000:ℚ),(31035188579/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0130_42 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4999093091007/5000000000000:ℚ),(177611/100000000:ℚ),(161363/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0130_42_valid : cap_relativeHlawka330Band3Box0130_42.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0130_42) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(175277459/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(175277459/2500000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0130_43 : RectangleCap := ⟨⟨(1/8:ℚ),(5/32:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(2497723486489/2500000000000:ℚ),(82323/10000000:ℚ),(99123/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0130_43_valid : cap_relativeHlawka330Band3Box0130_43.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0130_43) (p:=(69/20:ℚ)) (caps:=![⟨(3830977041/5000000000000:ℚ),(175277459/2500000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(141994299/500000000000:ℚ)⟩,⟨(16545469287/10000000000000:ℚ),(175277459/2500000000000:ℚ)⟩,⟨(16545469287/10000000000000:ℚ),(141994299/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0130_44 : RectangleCap := ⟨⟨(9/64:ℚ),(5/32:ℚ),(1/8:ℚ),(5/32:ℚ)⟩,⟨(1996427018089/2000000000000:ℚ),(466977/50000000:ℚ),(4113/500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0130_44_valid : cap_relativeHlawka330Band3Box0130_44.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0130_44) (p:=(69/20:ℚ)) (caps:=![⟨(11503122569/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(11503122569/10000000000000:ℚ),(16545469287/10000000000000:ℚ)⟩,⟨(16545469287/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(16545469287/10000000000000:ℚ),(16545469287/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0130_45 : RectangleCap := ⟨⟨(1/8:ℚ),(5/32:ℚ),(3/32:ℚ),(1/8:ℚ)⟩,⟨(9988564799081/10000000000000:ℚ),(164621/20000000:ℚ),(89371/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0130_45_valid : cap_relativeHlawka330Band3Box0130_45.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0130_45) (p:=(69/20:ℚ)) (caps:=![⟨(3830977041/5000000000000:ℚ),(141994299/500000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(16545469287/10000000000000:ℚ),(141994299/500000000000:ℚ)⟩,⟨(16545469287/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0130_46 : RectangleCap := ⟨⟨(1/8:ℚ),(5/32:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(1248764629783/1250000000000:ℚ),(82323/10000000:ℚ),(322551/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0130_46_valid : cap_relativeHlawka330Band3Box0130_46.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0130_46) (p:=(69/20:ℚ)) (caps:=![⟨(3830977041/5000000000000:ℚ),(175277459/2500000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(16545469287/10000000000000:ℚ),(175277459/2500000000000:ℚ)⟩,⟨(16545469287/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0130_47 : RectangleCap := ⟨⟨(5/32:ℚ),(3/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(249550453589/250000000000:ℚ),(1341641/100000000:ℚ),(322347/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0130_47_valid : cap_relativeHlawka330Band3Box0130_47.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0130_47) (p:=(69/20:ℚ)) (caps:=![⟨(16545469287/10000000000000:ℚ),(175277459/2500000000000:ℚ)⟩,⟨(16545469287/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(31035188579/10000000000000:ℚ),(175277459/2500000000000:ℚ)⟩,⟨(31035188579/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0130_48 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9963347992551/10000000000000:ℚ),(2434017/100000000:ℚ),(17723/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0130_48_valid : cap_relativeHlawka330Band3Box0130_48.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0130_48) (p:=(69/20:ℚ)) (caps:=![⟨(31035188579/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31035188579/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0130_49 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9968949266003/10000000000000:ℚ),(540951/50000000:ℚ),(1757301/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0130_49_valid : cap_relativeHlawka330Band3Box0130_49.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0130_49) (p:=(69/20:ℚ)) (caps:=![⟨(3830977041/5000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(31035188579/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(31035188579/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0130 : ChartReplay 64 225 50 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative139d40n64 (by decide) (139/99:ℚ) 48623135339354935241410454037928144589362491150645811900872848323818317129848232076983486193619791145742541757998238245721625113288791961868193553982783338587564497634783802437556809145837069992646024164014078746336513973287199950395433738898190575268755692060798929467644719552799618110531078610628326208764200459920437606820329819289734201601626901808666780007748937480784955169925898857466089238584297909682604319884376493943496236984271084301633657413790581136629077477325909748904165467400749593483297984629637756219253980858537379012962709005489245069928418897906276714862343755057363023012911096915661837196711440014163227570094832097077195549724381485205768657857777199936849965391494662989128862315190254359492408558777054310850674213672344276173891782042817674489005011484236355923505801590738042499839628665545680374078119626515784061453344025156380340968515586824452082499792140324239771356154911789046378135140148519163005976526240258914558349091808431138809795913082364588164202403089849112474212306678164354828941346633345219075767843429224947296413212672561979425527357525037010169002358741361501992814987726946851980667311646731656017809327596757252843148669038931381049693379812616295715304810755310813780941835779586396614698606239100613964530298351961689661364688015790401326865398532570112751181338399326934237866620497037663931122588464760276264766728220769920936799439985972697813600843214608653358361401127706186485322279118204703628298248335723536875893358468025616368894162252078173565989930996725007196048258420335356517712814717162891124102936250694345855338863975448101119995282053916325960764569889286332045992177275585408350337667809475166260657385205056213796975526824099715623522290762926007332352531743960241183134962221571808503432889480152197431695636344314009790691811895039497591946437274608807959546403436660697346183487948846089109620779643665362694028341209999718737322852515659175029048043615169061107567802020205888491922191991695981083968283947249713235062915287709168282160685555468250223247969484063925739226808081241842609473423401043416857588626114097136454650749026772478676549880839252429093927979739801948447586331917470439955337247831739473818230638445878291848811666692046995728294244081777307558373571118789422744307945805668055062801789766707146388480996582499079753632857911694716140794715507461329034222985375161497766467975155267016165696678889018922764777261847216697795606866144085160963739544383697898433285031137882553851900559679437879037993818782865136684994028374950582798113021733856055998232345243873028656608432045440775864881310955311754081349438667813897816659500369070186224124687745413762649647561771001889111447625305290092330586432912463221770120431237396902355927054412046790730658174832649676364241622303974138950168517796415884343565578271260771635735421492515647471603723789492894380942207462330321725737810837278265463296768327575666702586621178075781455895149439895209345053966825593259017214927164311894252538829210026095778008070559095663033232344693932780100634531252776844238042116387908135293279033277242744331487489622545045015847716408562271231681159866498396897887870910940027752549319076069791584546528443670357311757932114038453475321829146613126269449332481915132752296139820682135026149650802665929325179681071273831259101640330986112678913008461477205331159522474961707680129955495215683574762505417003221126366083129425826585797717754977685168168942438815769621110845677741705983884238870553876970826879184087461814800538672368024714270657502223938173390316128080050858490566355089858311270802764109472699741949520394324934888119587864878556188482713654922444346267052239729944972097414788716683826518583734678701224037620603041379057850808672339245934210999792950864976377598889667308690580136049250429656910646755187004680503754905180262458273720117411124584259034395685625927939534372440221072599379777360775421529549032088639602921843661111708751977428201069754679789749238634931596367115859318449866614562169380162016317324483140339800371716695929328386202514736294351283828468924796559540038541014851189227938204701404041091986310263288234804985701733757061832578116479213454256321640594191740275995667700957118284021895631962212705551612298680491749761522080396104213630093511330739978904855261607542967665334781008674170296362137046516379712618543159751946584355897640321475589782965955943652792142612129662237883286017043028611984910101552931451536717536085966926603079183607881313261000843405898122566205421632588434541497298140008540408743134852887370478838185234074408409607674956156894338825464795047014072657812104831274833346718474930773689382953816264536257489979908426094298926659127480771949290111474644166012728399638392395860480089975823897977794888670498421220910892218846948247915000311246805396262730954234171181260765876074029056765304756798926128539424543349897830334469279175181747215715304022389497817923219649183939726292282424071643146863398208755143685404291896121038805091687443759803025838002499669808612060842211339288099798588347444735773815736650349148354930218250815030742008339920615739083782314343693143385003274097738019025921836716260246723549396331544174358127697120446965083839883386801489713847510009175149120759749835388159116305985032285752432324759511323399656597668596369698709025126276769785036176683644936088258314637970132217332720376827655861785019449198882909876282309429452436449924788595184661581762721390112282532507732052509889193415386676744435238630951159155625088666541429157701040546985542204040240736076850827828512608421677087506044393274645254491027622735076176389604530453308830021573408219716662554552449497659946368194547654752724080363438476762823860013380178317036975306102107436005715769523071091736562960629567995783056095354330907527879631744630808290366423131 j.val
  caps := ![cap_relativeHlawka330Band3Box0130_0,cap_relativeHlawka330Band3Box0130_1,cap_relativeHlawka330Band3Box0130_2,cap_relativeHlawka330Band3Box0130_3,cap_relativeHlawka330Band3Box0130_4,cap_relativeHlawka330Band3Box0130_5,cap_relativeHlawka330Band3Box0130_6,cap_relativeHlawka330Band3Box0130_7,cap_relativeHlawka330Band3Box0130_8,cap_relativeHlawka330Band3Box0130_9,cap_relativeHlawka330Band3Box0130_10,cap_relativeHlawka330Band3Box0130_11,cap_relativeHlawka330Band3Box0130_12,cap_relativeHlawka330Band3Box0130_13,cap_relativeHlawka330Band3Box0130_14,cap_relativeHlawka330Band3Box0130_15,cap_relativeHlawka330Band3Box0130_16,cap_relativeHlawka330Band3Box0130_17,cap_relativeHlawka330Band3Box0130_18,cap_relativeHlawka330Band3Box0130_19,cap_relativeHlawka330Band3Box0130_20,cap_relativeHlawka330Band3Box0130_21,cap_relativeHlawka330Band3Box0130_22,cap_relativeHlawka330Band3Box0130_23,cap_relativeHlawka330Band3Box0130_24,cap_relativeHlawka330Band3Box0130_25,cap_relativeHlawka330Band3Box0130_26,cap_relativeHlawka330Band3Box0130_27,cap_relativeHlawka330Band3Box0130_28,cap_relativeHlawka330Band3Box0130_29,cap_relativeHlawka330Band3Box0130_30,cap_relativeHlawka330Band3Box0130_31,cap_relativeHlawka330Band3Box0130_32,cap_relativeHlawka330Band3Box0130_33,cap_relativeHlawka330Band3Box0130_34,cap_relativeHlawka330Band3Box0130_35,cap_relativeHlawka330Band3Box0130_36,cap_relativeHlawka330Band3Box0130_37,cap_relativeHlawka330Band3Box0130_38,cap_relativeHlawka330Band3Box0130_39,cap_relativeHlawka330Band3Box0130_40,cap_relativeHlawka330Band3Box0130_41,cap_relativeHlawka330Band3Box0130_42,cap_relativeHlawka330Band3Box0130_43,cap_relativeHlawka330Band3Box0130_44,cap_relativeHlawka330Band3Box0130_45,cap_relativeHlawka330Band3Box0130_46,cap_relativeHlawka330Band3Box0130_47,cap_relativeHlawka330Band3Box0130_48,cap_relativeHlawka330Band3Box0130_49]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0130_0 : ReplayLeaf 225 50 := (decodeReplayLeaf 16 3930450454984676454429741885823313989430206900555273712198800733555712710364621907344983981307625914028631733502375795751058307035333896038831970280385566391242482824177653910837791544860710498059919069255771933153048109979614945882149531851653376 (-282935236049679807/62500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0130_1 : ReplayLeaf 225 50 := (decodeReplayLeaf 16 3930450272656156899937477018103429448399516225444762779396970806047405974347753786267541996811281231783316585408628254278062884958104772554617473566458865380391706092785395466944197787279581250526381676720368439424388004998558484372299196874588416 (-565870449440723973/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0130_2 : ReplayLeaf 225 50 := (decodeReplayLeaf 16 3930074415436366080067597954517385237557092332968425380144481280615560394358010840266707130146467161654449974775808706803586841459245210184000988278282740593569136510758639591528947547765836069179938088851363430962627099870718887722826892565250304 (-1131632686270660089/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0130_3 : ReplayLeaf 225 50 := (decodeReplayLeaf 16 3930074181013983581702990478053583115690774017291603512143090085191111275682316876976375416484138240877106641963192383704338043569042653054395956644435468733481389092398932026915405597995399540825470549155139541444443971754633111973126484190527744 (-45265303877279469/10000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0130_4 : ReplayLeaf 225 50 := (decodeReplayLeaf 16 3923496158729016067900500948104656671888033070336154239471615407130911578845063810678237150964829298889874293343951119924245660693977230277273002172547607292375475181617806204022020643147904074144799766343993646957197838266789844305629178973012096 (-45189540887987379/10000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0130_5 : ReplayLeaf 225 50 := (decodeReplayLeaf 16 3929305457928212084455750936053308051402700635013182259380799531130064411843247052804245227348552253894618560011584318062049363550439616473607367487638852154063805939100520173337377702045018553474326297913236696783312638718792233469045010938691840 (-565705635559962657/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0130_6 : ReplayLeaf 225 50 := (decodeReplayLeaf 16 3929305457928212378578770072728561471891928978332376916952139580532434799286340363881906768408325464939037296435153678543278756693721797578006110650795106836302847893029230426708526859149765714468455534192890279591587565625400600757563522783609088 (-282852815810970943/62500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0130_7 : ReplayLeaf 225 50 := (decodeReplayLeaf 16 3918041905251440758799230955027414261676558457030738601809164143970785109190372067688933589604860978141155255636582119779811391900688240828272688578390945287252623530986794447257019355619399307613214738423994195375272499544503594333843657582002304 (-564084010695188891/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0130_8 : ReplayLeaf 225 50 := (decodeReplayLeaf 16 3930473402331221282400244380634132470909901149208700295586014344171731813332783713545098541329699978105660308440665914554418203659629179569430154653741349801951793569457643290741854181906851064724324898757093515182700057793295771185216481429258496 (-1131747568516198293/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0130_9 : ReplayLeaf 225 50 := (decodeReplayLeaf 16 3930158078179953305013476269500884335511222110529999344241901921966667584539275721200033650769297187702678860955116993937976738398048403687478032904877563962654961509788866056171795203751383026110017096606600039333913004383455321399089925886804224 (-282914191378280817/62500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0130_10 : ReplayLeaf 225 50 := (decodeReplayLeaf 16 3930099576772077702189551111391366689530426412951457721612861864330185706950195480436558175110785225666696694159780824321614919434569344497095529451393452658995109438238360841353688854775902068432634762142848125857656144644125860756432913332928769 (-2263279891383704079/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0130_11 : ReplayLeaf 225 50 := (decodeReplayLeaf 16 3930152399948913634007360185260841987166069024715450495624890105292896678851368394422311672392947442808782764089512859773992071530180755110753773003485889206067579529433222859285179105207451269994761633201505057417076401410801229162735753532031105 (-452662049219629179/100000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0130_12 : ReplayLeaf 225 50 := (decodeReplayLeaf 16 3930484810887165054077383695819968276131660551124835114250608299237532810631864887590121897293515306895440185244778707419410351928604652603909477416821423734246631702299678616349791607459184001835391311209742004280548200683126060738068419949113475 (-282937713112489431/62500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0130_13 : ReplayLeaf 225 50 := (decodeReplayLeaf 16 3929236615888578952943796529696056271470326947298685656877318935041085361043022490458858489445632908469990093139431267575122902712665222750735908329913030430411963464482394703765391864786527674231571180883728440394135639005129949175692351269224579 (-1131391443118409823/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0130_14 : ReplayLeaf 225 50 := (decodeReplayLeaf 16 3929372320401060577038845608817918454382788915124592514751239993597913938182028870057628086711958901280121295373858265855281259188517204152481929204547535002750173388191684262374364172562284756396167058103313782748892308663371972193888600465137795 (-2262861018124021203/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0130_15 : ReplayLeaf 225 50 := (decodeReplayLeaf 16 3930484810887165054077562986818178743369622509884849399329656587967982626449009185555299311090343093584527000661084931350855441801286882992285954116203283183718364085442817947045689169107308801502424812384970499906768017223759902816498424556470401 (-22635017130182457/5000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0130_16 : ReplayLeaf 225 50 := (decodeReplayLeaf 16 3929236615888578952943651940181370410766588474590688739040344239510037144420882373134348890690446840530549851201525968968635665929019199970686826297235135793445360245576689170907972506290230946593534210556611878676301967368020713152286052564488321 (-452556584005662999/100000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0130_17 : ReplayLeaf 225 50 := (decodeReplayLeaf 16 3929372320401060577038701019303232593679050442416595596914265298066865721559888752733118487956772833340681053435952967248794022404871181372432847171869640365783595074908261092184174336229965352152862901757626006663514685652546966966826221659975809 (-282857628542198181/62500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0130_18 : ReplayLeaf 225 50 := (decodeReplayLeaf 16 3930208270616720381236242142504055937461396848199359119095881397591013164210574090693828669139816638391943292404247102065591842414471160987862171362197204810863980852530858947883950799187062918963755188841363890964971683718162338538612042255794449 (-2263342483082056977/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0130_19 : ReplayLeaf 225 50 := (decodeReplayLeaf 16 3930484810887165054077562986818178743369622509884849399329656587967982626449009185555299311090343093584527000661084931350855441801286882992285954116203283183718364085442817940737777772577405278419889124610625881215444708997989676167761343122948227 (-22635017130182457/5000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0130_20 : ReplayLeaf 225 50 := (decodeReplayLeaf 16 3929239168487854256575271491374237881881777392569704018626243629494597267012459718399180481686505110508816791149637965342448297961320099360141133705122238109921214442654866281646260230388589191490676227356335405362641886222316774340402501868834947 (-2262784338479475441/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0130_21 : ReplayLeaf 225 50 := (decodeReplayLeaf 16 3929374846953404534577717232763473241551848526640959913520871057618358163636682707045400566449259397657057141488058384959366433698192430274849333747755516182383449833233565839271997689216598962536001644250814854699021803078216957286199744355909763 (-2262862512331283799/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0130_22 : ReplayLeaf 225 50 := (decodeReplayLeaf 16 3930351867349409356368838025800983538360478286911870618301884498617791584992134356986442730833714197839885770281770963091480984725119901073682765589277006048086449075581034631567875396121740454486822873856140793899958503283578173884289547626316044 (-565856287085260831/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0130_23 : ReplayLeaf 225 50 := (decodeReplayLeaf 16 3930522631031526311961726933780137635997906574224786701542556192849144971328508810978729691669928572812608073707712172672443083767264757007251841870503492246178022858841758546792195775678527214081397817643820071421249476948806676405750735349711123 (-4527046920164833047/1000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0130_24 : ReplayLeaf 225 50 := (decodeReplayLeaf 16 3930493797078490377809901798624337550239568590057971994715928407636729915844808894816604832666469646544252239443999533747331106313515875073773268660853369868217661118103905435212178385624596615581029054953629386857327380967581101395345001080127763 (-2263506860396675509/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0130_25 : ReplayLeaf 225 50 := (decodeReplayLeaf 16 3930437353378193584960429956361462536256355188379557505527929522874139258235742219155479570535246737070791190390393865235254914682098541574342628479719680024851002370410849818999946985700035894283044730589960627633176512469386512586091036312305939 (-1131737192239422621/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0130_26 : ReplayLeaf 225 50 := (decodeReplayLeaf 16 3930440322728370676386735294824365821643822143826404091840950043083136782934052382996977205840825198561317650683115571576385572025874868319291698829736633267428055545142451700167095624252901849083036452667682836436440695743987108435057911566139673 (-226347605155650041/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0130_27 : ReplayLeaf 225 50 := (decodeReplayLeaf 16 3930531747457508579879598180542958343197444216216639886580034804032060638935214544015827831242681555705575085777840582292778266978502849405785358351586652593234345015332272874813840587122855665870197989930609383920447200234571606987883338991108377 (-2263528726109587089/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0130_28 : ReplayLeaf 225 50 := (decodeReplayLeaf 16 3930365359659863734400525237422629428757972831291743655846396725434509284956046616427961823618745289613641864968824399057767249089952776758332830274968663878004689695152267451512314768114073679825012321288946645675571128413297661363296890515443840 (-282929112882192719/62500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0130_29 : ReplayLeaf 225 50 := (decodeReplayLeaf 16 3928925250870880875031265557249035910119878541469283409018785116932015620142010331818511662621228729006413064179855365724337848664007612801523946224759950312070195304835586947480041057840456868672706305022441124806955039094669290660816720507535490 (-1131301787731993233/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0130_30 : ReplayLeaf 225 50 := (decodeReplayLeaf 16 3930509451284248774625514132915135643601174290958435434924332039178619839593842497340439935496645259181246457957832693866853190213923608999176501313985805015384921979796539544314946694568130780281722892618552111222956798731708478887648933280973075 (-2263515927515490157/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0130_31 : ReplayLeaf 225 50 := (decodeReplayLeaf 16 3930480591284281467528256440242729159467533195733609337050866859720552244721690475921999361489454801963749812239727546211225641952892388643739541836329090105259978129696602276292740036576571149473748329915796132086040466070388837971518723002958099 (-565874812171269177/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0130_32 : ReplayLeaf 225 50 := (decodeReplayLeaf 16 3930411879479305344658075992403075803951579667029681924416677617817542899184179106945573998359288116547678355807705812794830527959182058995357592204214385881599383395324037628760347812966456935412653823749013757424785285103594713134600991821234457 (-1131729855726262893/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0130_33 : ReplayLeaf 225 50 := (decodeReplayLeaf 16 3930529481374478428654321190568314150424745399940463871251826067537082746012000293913013659125578602467594228513561928210092268988826829041884459961857131699592682520957318325885554051680751705542467220048873553821119450394360786362674800682303769 (-1131763710856927317/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0130_34 : ReplayLeaf 225 50 := (decodeReplayLeaf 16 3930278675472235862937607616863544503145801691686918612065487871005281912258028734331528096712836633289681825867921439341825192930680165315129843638976247612110477897730846053382262414436550226440304177384272615099872969501381314003820604296233241 (-905353189550454317/200000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0130_35 : ReplayLeaf 225 50 := (decodeReplayLeaf 16 3930375101212198903258891790708632158260005295460391774814462569514880285594097885129743558389371501263364592710370038861468547073071419236825217167897064229518628031923013191444151085326951018036749707988407860194285578831773452955722819448971392 (-2263438540929420359/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0130_36 : ReplayLeaf 225 50 := (decodeReplayLeaf 16 3929125082928416103081665757445745515770531832234620654846059688393218117205730255804907467615571733502139405454380327846180808849744143758414136249537884227708044490000933062165632468120704434814686838782770999817545017668595804123261601160614018 (-2262718631590001667/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0130_37 : ReplayLeaf 225 50 := (decodeReplayLeaf 16 3929236850310960930436926921786656667905694696756774403938868795034094615171401435130653204555901890840198974060169322818134707662264070850224850000907485055491464970464928603031148834995281645546311122501780210193114390242568366989125908679639168 (-1131391516930532129/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0130_38 : ReplayLeaf 225 50 := (decodeReplayLeaf 16 3930384217638181428380029572396728083388881672464345889497652093667014031923774887126115089385360865570255082628781031433023060628260039392754687611278772493067537310243137599886742512821276506591076222506391629830484369643446917278077985687044364 (-2263443756558547453/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0130_39 : ReplayLeaf 225 50 := (decodeReplayLeaf 16 3930519218883515866992148931271052209914534484251819338899239129212010654405539371598099890600784705558428880531258479274227820444108358875214831285881378962432150067840038558589249000169836823680051951332245533866414922363303205372347008892764428 (-2263521488150739543/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0130_40 : ReplayLeaf 225 50 := (decodeReplayLeaf 16 3926709672840899365496539690098624321778743182314995404398378103289576499576414823907585720378824323690317946915893062604269014625186913478092005000330706718651416032244158067754507574702091758714398218483598413111072621171079994071927124390805761 (-2261327681677095379/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0130_41 : ReplayLeaf 225 50 := (decodeReplayLeaf 16 3927406714771517754098643723753893033539322216882685617525968070792228243693528815875619226528168796397501478068998071466185196863795395262923636374773475883864879409231784328389149305809283782788732958568650308457183137955227780952489346863169793 (-282716131723396309/62500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0130_42 : ReplayLeaf 225 50 := (decodeReplayLeaf 16 3925642477968462382546963508822405543401331868151288204944529278860672297222028889214217300817287165948159895295824295369141015969802253492607737615612974057975183214911566481060174481466071694787546259422318008942830929291127215823748709057806466 (-452142622359692131/100000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0130_43 : ReplayLeaf 225 50 := (decodeReplayLeaf 16 3929954000472603905279853930791255633750584747908360363780836836053440248820651680552961293211528049453194554155151605495168694979973453781558929336969554476872980269047943449748477955210747510905275562272364933568046848520044750643699886097731715 (-2263196038902490597/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0130_44 : ReplayLeaf 225 50 := (decodeReplayLeaf 16 3930471709280681367487600783639830752752808085719345578416053904466422967898898176290079897086528774439136607365635990215474981122924916978585802828533937332578322509495926503732169666366268709780590715399698846151899477390517569739692279568752771 (-2263494143321295819/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0130_45 : ReplayLeaf 225 50 := (decodeReplayLeaf 16 3929302202061789948761046057992148569871284462424247785406536790288800818310216178254550936055224763708887168952373368458766843287439948205803322296820141614673806915047102321217468303370220089640364277204243745499990881988706453943200990273142915 (-2262820632294591063/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0130_46 : ReplayLeaf 225 50 := (decodeReplayLeaf 16 3930471657186818691195771893198325191159308091850640013216054503496977194614281819258852337005589557938457650500324033486706379380512010357647687559541526173142586216573467905854146094941942716273039871412676277686365448670625651663263330792034432 (-282936765918368547/62500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0130_47 : ReplayLeaf 225 50 := (decodeReplayLeaf 16 3929302202061789948761011356508623963302387228974328523483184241017358967610080772044641361655373714932292637320100211505707750227433219997062993135395147780417435959084282945147865743688918160978679141831945861786317901278807934376646831625535616 (-141426290654274729/31250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0130_48 : ReplayLeaf 225 50 := (decodeReplayLeaf 16 3929983199082679008506865022934708557501495941623059444507411346996411778172550074739704611688842870478937697744115311980109614255239228962897986307730475670667432222649190269616004966647798961899614894763142507177635720839165447203313443736092970 (-11316064260766731/2500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0130_49 : ReplayLeaf 225 50 := (decodeReplayLeaf 16 3930472282313171635960047915394490413497454848659055338475221651745510658254959496438964225986455087109810855137278346133973474849792907903655066239850334423386905949899435512315738193666373810613278480870183232657252962327408415525948926995120257 (-565873616611086173/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0130_50 : ReplayLeaf 225 50 := (decodeReplayLeaf 16 3929302202061789948761011356508623963302387228974328523483184241017358967610080772044641361655373714932292637320100211505707750227433219997059104987593091037370204594298117460676586969063672515702693773972477043799176586088378546391628622694547585 (-452564126972460831/100000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0130_51 : ReplayLeaf 225 50 := (decodeReplayLeaf 16 3930491166338421079033745472932064978306512362387340760959445618297484035202524864647887445205213763615090398441840629871273007386392837321435847439536675081443800360528023726975742156005057358885436860233890658708674041476862670575163220826226963 (-4527010742588035959/1000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0130_52 : ReplayLeaf 225 50 := (decodeReplayLeaf 16 3930530132547763209688428910164105805050781470488823878518376938026667793797852036647021004478220770591499711374057290559916536367904490736008696278264249267752049257641207126504040697835617094033592498705631831757906396383045732459704959569461523 (-1131763907465327217/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0130_53 : ReplayLeaf 225 50 := (decodeReplayLeaf 16 3928913113000858120226180820177462474750068682508854065022406272004418669459138261008020627081817282394939604839734787529902290838517416148443016151389529505054990247520492587457508311908583382665643943134566584119562986955843449501163900222222466 (-1131298302320367041/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0130_54 : ReplayLeaf 225 50 := (decodeReplayLeaf 16 3930474131645300059507749438665875390295144507492693832492968623276991593823650482028722779940043974234232762523983041157102456203887952373501942682907387893105036625991130555195830443207198966410645612024388471846165183242945890929752347929182483 (-905398225623741381/200000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0130_55 : ReplayLeaf 225 50 := (decodeReplayLeaf 16 3930528595778812067062848009704102486293382276522110005366369232719425160651748925276557282067973202067736781923595131777275595473073895576154039450540336503825550722681194196543718589195736269399091418571832445746049360693305391404926627904192787 (-2263526900387508019/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0130_56 : ReplayLeaf 225 50 := (decodeReplayLeaf 16 3929093019155889366232307044014143913254853281049462614557438057977151048061524469751398397124650734167817701866468863225561628541170486395277771551245795889747863532085889121090005809963009771372234322068849810334340402127702075458577716643393666 (-45254003925370257/10000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0130_57 : ReplayLeaf 225 50 := (decodeReplayLeaf 16 3929206687964424844734568560370556369882124217731812622273623606278120647683714803782668848832998704294477308219948286619320991662931525048741915934236175160047958405697726340708320820519776023689794399008799477146184080561827379908662470802964608 (-282845710604531249/62500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0130_58 : ReplayLeaf 225 50 := (decodeReplayLeaf 16 3929602236664338017813778818926058866575171985536845633063970182615569967843153035509275585832919336988338286451293892973360806728257206038729658319801773741614827449392317140671798002159781833284849050790131046545869328940219929822596145714528524 (-2262993424204604847/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0130_59 : ReplayLeaf 225 50 := (decodeReplayLeaf 16 3930384920905328788964441609369236350621847346673067862608399236770501658823865916199528461980038314611340490638469880184029788189585203576798919171999004947053926027234920076157791286562640299582862981895047613317794632504085047945779951103344908 (-565861047229660127/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0130_60 : ReplayLeaf 225 50 := (decodeReplayLeaf 16 3930520104479182934843009291615409659787060517037987982519784951854510933374985221547852911131724466595363046885194763185868819119188671722829951014441202756943579297479405511816420354476546726782202664403152128954865798560921337279878111014387980 (-1131761006303154227/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0130_61 : ReplayLeaf 225 50 := (decodeReplayLeaf 16 3927507802912197520214883785610285543609212841978734470496775573914251289471763684548773530289937302989192678881023245769826108040625368479344650444542982329186033416235085170432632122696604332822521283910623623558337762785469806969891053500334337 (-1130893641991072339/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0130_62 : ReplayLeaf 225 50 := (decodeReplayLeaf 16 3927741678309044483517581839136009582547295226153933882120088683279065246211599887786741565161221498923217252652176950074051418785092048494327850063635866729424928697777493287027253769316720163632479245890139364153682274247351759381099281296359681 (-1130961002662851761/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0130_63 : ReplayLeaf 225 50 := (decodeReplayLeaf 16 3928451144625930433983441257039926594887712704618689206580327626088683884580461305504816513987268081719161301464698276066860454347327093840091661292110195272420769585988082667125397270320560969230141014462352171455421969651513267367670164755546369 (-452466111248970867/100000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0130_64 : ReplayLeaf 225 50 := (decodeReplayLeaf 16 3925553215134628741848910144903983950554097788296972469989437465798373238874004359767665087079982786835655201723402677570474798257915768187623741331248350903320999787450288613869138917190770476528052757699151335711829451684196518714294479690444930 (-1130330837096744843/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0130_65 : ReplayLeaf 225 50 := (decodeReplayLeaf 16 3929959079624222603743916223000196302584290963109236634500135156662017639457509482511461325414051153861327589197682759145649919636989062957382950970178849317624708325912387672525893168091298688387203238757997187054465732570297859051230232489603200 (-282899866681326317/62500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0130_66 : ReplayLeaf 225 50 := (decodeReplayLeaf 16 3929599631971200151151733252569217820156691482419500813765828748594918389294867620919852188942187890531676520952940174770890026472195131251872927738667192167496368425975792979944610456304258775891873575247070104946419373632695920558569947650818304 (-141436996621765421/31250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0130_67 : ReplayLeaf 225 50 := (decodeReplayLeaf 16 3930486347656116150940042188635501113149917134029051694274337245991864980199223372009139932373299349567117117919802482139133663395309640403147810535328386347306832341337643300449345704668228440897101958467452809665814500933903235519589846130589953 (-2263502558202669591/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0130_68 : ReplayLeaf 225 50 := (decodeReplayLeaf 16 3930241167891050751539690641625714045250641522698237784069486315200356186518201508640542600514254825952885104287391023480928554673798231989060160824097181710357483113676052271134383051379446264695483252509491716529244475718901702779461106217746689 (-45267227675367297/10000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0130_69 : ReplayLeaf 225 50 := (decodeReplayLeaf 16 3927292707352874609194666496437295947978474243876468864686636553702039251657200912744730549907716611427264923805832485766212052106180030120235715590791901524829886121255708715141004540862105711903602674015386380628620203091786158301599001310363905 (-2261663404684735587/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0130_70 : ReplayLeaf 225 50 := (decodeReplayLeaf 16 3926599911072071078362447197915321355316882449594297287005765813238836777951418827573812253972371009105265608207268641097494679498732012772225135809752380923553878887203848238828053994181201372565367653752530727070820558034229583120220726691647618 (-45225289260448509/10000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0130_71 : ReplayLeaf 225 50 := (decodeReplayLeaf 16 3929171472513201402292071563058046600614914572519658623925809705110441461468755459350488357282392764165440813849226635105342677579780987584455989582455668937926942470669836738607608540049325388172042252365480754746354972679757808954062963329015936 (-1131372686547358143/250000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0130 : ChartTree 225 50 :=
  .split 2 true
    (.split 1 true
      (.split 0 false
        (.split 1 false
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band3Box0130_0)
            (.leaf leaf_relativeHlawka330Band3Box0130_1))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band3Box0130_2)
            (.leaf leaf_relativeHlawka330Band3Box0130_3)))
        (.leaf leaf_relativeHlawka330Band3Box0130_4))
      (.split 0 false
        (.split 1 false
          (.leaf leaf_relativeHlawka330Band3Box0130_5)
          (.leaf leaf_relativeHlawka330Band3Box0130_6))
        (.leaf leaf_relativeHlawka330Band3Box0130_7)))
    (.split 1 true
      (.split 0 false
        (.split 2 false
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band3Box0130_8)
            (.leaf leaf_relativeHlawka330Band3Box0130_9))
          (.split 1 false
            (.split 0 true
              (.split 2 false
                (.split 2 true
                  (.split 1 false
                    (.leaf leaf_relativeHlawka330Band3Box0130_10)
                    (.split 0 false
                      (.split 1 true
                        (.leaf leaf_relativeHlawka330Band3Box0130_11)
                        (.split 0 true
                          (.split 2 false
                            (.split 2 true
                              (.leaf leaf_relativeHlawka330Band3Box0130_12)
                              (.leaf leaf_relativeHlawka330Band3Box0130_13))
                            (.leaf leaf_relativeHlawka330Band3Box0130_14))
                          (.split 2 false
                            (.split 2 true
                              (.leaf leaf_relativeHlawka330Band3Box0130_15)
                              (.leaf leaf_relativeHlawka330Band3Box0130_16))
                            (.leaf leaf_relativeHlawka330Band3Box0130_17))))
                      (.split 1 true
                        (.leaf leaf_relativeHlawka330Band3Box0130_18)
                        (.split 0 true
                          (.split 2 false
                            (.split 2 true
                              (.leaf leaf_relativeHlawka330Band3Box0130_19)
                              (.leaf leaf_relativeHlawka330Band3Box0130_20))
                            (.leaf leaf_relativeHlawka330Band3Box0130_21))
                          (.split 2 false
                            (.split 2 true
                              (.split 1 false
                                (.leaf leaf_relativeHlawka330Band3Box0130_22)
                                (.split 0 false
                                  (.split 1 true
                                    (.split 0 true
                                      (.split 2 false
                                        (.leaf leaf_relativeHlawka330Band3Box0130_23)
                                        (.split 2 true
                                          (.leaf leaf_relativeHlawka330Band3Box0130_24)
                                          (.split 1 true
                                            (.leaf leaf_relativeHlawka330Band3Box0130_25)
                                            (.split 0 false
                                              (.split 1 false
                                                (.leaf leaf_relativeHlawka330Band3Box0130_26)
                                                (.leaf leaf_relativeHlawka330Band3Box0130_27))
                                              (.leaf leaf_relativeHlawka330Band3Box0130_28)))))
                                      (.leaf leaf_relativeHlawka330Band3Box0130_29))
                                    (.split 0 true
                                      (.split 2 false
                                        (.leaf leaf_relativeHlawka330Band3Box0130_30)
                                        (.split 2 true
                                          (.leaf leaf_relativeHlawka330Band3Box0130_31)
                                          (.split 0 false
                                            (.split 1 true
                                              (.split 1 false
                                                (.leaf leaf_relativeHlawka330Band3Box0130_32)
                                                (.leaf leaf_relativeHlawka330Band3Box0130_33))
                                              (.leaf leaf_relativeHlawka330Band3Box0130_34))
                                            (.leaf leaf_relativeHlawka330Band3Box0130_35))))
                                      (.leaf leaf_relativeHlawka330Band3Box0130_36)))
                                  (.leaf leaf_relativeHlawka330Band3Box0130_37)))
                              (.leaf leaf_relativeHlawka330Band3Box0130_38))
                            (.leaf leaf_relativeHlawka330Band3Box0130_39))))))
                  (.leaf leaf_relativeHlawka330Band3Box0130_40))
                (.leaf leaf_relativeHlawka330Band3Box0130_41))
              (.leaf leaf_relativeHlawka330Band3Box0130_42))
            (.split 0 true
              (.split 2 false
                (.split 2 true
                  (.split 1 false
                    (.split 0 true
                      (.split 1 true
                        (.leaf leaf_relativeHlawka330Band3Box0130_43)
                        (.split 0 false
                          (.split 2 false
                            (.leaf leaf_relativeHlawka330Band3Box0130_44)
                            (.leaf leaf_relativeHlawka330Band3Box0130_45))
                          (.split 2 false
                            (.leaf leaf_relativeHlawka330Band3Box0130_46)
                            (.leaf leaf_relativeHlawka330Band3Box0130_47))))
                      (.split 1 true
                        (.leaf leaf_relativeHlawka330Band3Box0130_48)
                        (.split 0 false
                          (.split 2 false
                            (.leaf leaf_relativeHlawka330Band3Box0130_49)
                            (.leaf leaf_relativeHlawka330Band3Box0130_50))
                          (.split 2 false
                            (.split 2 true
                              (.split 1 false
                                (.split 0 false
                                  (.split 1 true
                                    (.split 0 true
                                      (.split 2 false
                                        (.leaf leaf_relativeHlawka330Band3Box0130_51)
                                        (.leaf leaf_relativeHlawka330Band3Box0130_52))
                                      (.leaf leaf_relativeHlawka330Band3Box0130_53))
                                    (.split 0 true
                                      (.split 2 false
                                        (.leaf leaf_relativeHlawka330Band3Box0130_54)
                                        (.leaf leaf_relativeHlawka330Band3Box0130_55))
                                      (.leaf leaf_relativeHlawka330Band3Box0130_56)))
                                  (.leaf leaf_relativeHlawka330Band3Box0130_57))
                                (.leaf leaf_relativeHlawka330Band3Box0130_58))
                              (.leaf leaf_relativeHlawka330Band3Box0130_59))
                            (.leaf leaf_relativeHlawka330Band3Box0130_60)))))
                    (.leaf leaf_relativeHlawka330Band3Box0130_61))
                  (.leaf leaf_relativeHlawka330Band3Box0130_62))
                (.leaf leaf_relativeHlawka330Band3Box0130_63))
              (.leaf leaf_relativeHlawka330Band3Box0130_64))))
        (.leaf leaf_relativeHlawka330Band3Box0130_65))
      (.split 0 false
        (.split 2 false
          (.leaf leaf_relativeHlawka330Band3Box0130_66)
          (.split 0 true
            (.split 1 false
              (.leaf leaf_relativeHlawka330Band3Box0130_67)
              (.split 2 false
                (.leaf leaf_relativeHlawka330Band3Box0130_68)
                (.leaf leaf_relativeHlawka330Band3Box0130_69)))
            (.leaf leaf_relativeHlawka330Band3Box0130_70)))
        (.leaf leaf_relativeHlawka330Band3Box0130_71)))

private def supportIndex_relativeHlawka330Band3Box0130 {n : ℕ} (start : ℕ) (h : start+n≤225)
    (j : Fin n) : Fin 225 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0130_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0130.support (supportIndex_relativeHlawka330Band3Box0130 0 (by decide) j)).witness).Valid supportGridRelative139d40n64 (139/99:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0130_through128 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0130.support (supportIndex_relativeHlawka330Band3Box0130 64 (by decide) j)).witness).Valid supportGridRelative139d40n64 (139/99:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0130_through192 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0130.support (supportIndex_relativeHlawka330Band3Box0130 128 (by decide) j)).witness).Valid supportGridRelative139d40n64 (139/99:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0130_through225 : ∀ j : Fin 33, ((model_relativeHlawka330Band3Box0130.support (supportIndex_relativeHlawka330Band3Box0130 192 (by decide) j)).witness).Valid supportGridRelative139d40n64 (139/99:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0130 : ∀ j, ((model_relativeHlawka330Band3Box0130.support j).witness).Valid supportGridRelative139d40n64 (139/99:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0130 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0130_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0130 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0130_through128 a
    rwa [hEq] at hValid
  by_cases ht192 : j.val<192
  · let a : Fin 64 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0130 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0130_through192 a
    rwa [hEq] at hValid
  by_cases ht225 : j.val<225
  · let a : Fin 33 := ⟨j.val-192,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0130 192 (by decide) a=j := by
      apply Fin.ext
      change 192+(j.val-192)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0130_through225 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0130_0_valid : leaf_relativeHlawka330Band3Box0130_0.Valid model_relativeHlawka330Band3Box0130 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0130) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band3Box0130_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0130_1_valid : leaf_relativeHlawka330Band3Box0130_1.Valid model_relativeHlawka330Band3Box0130 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0130) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band3Box0130_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0130_2_valid : leaf_relativeHlawka330Band3Box0130_2.Valid model_relativeHlawka330Band3Box0130 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0130) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band3Box0130_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0130_3_valid : leaf_relativeHlawka330Band3Box0130_3.Valid model_relativeHlawka330Band3Box0130 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0130) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band3Box0130_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0130_4_valid : leaf_relativeHlawka330Band3Box0130_4.Valid model_relativeHlawka330Band3Box0130 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0130) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka330Band3Box0130_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0130_5_valid : leaf_relativeHlawka330Band3Box0130_5.Valid model_relativeHlawka330Band3Box0130 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0130) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 false false).bisect 1 false false) leaf_relativeHlawka330Band3Box0130_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0130_6_valid : leaf_relativeHlawka330Band3Box0130_6.Valid model_relativeHlawka330Band3Box0130 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0130) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 false false).bisect 1 false true) leaf_relativeHlawka330Band3Box0130_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0130_7_valid : leaf_relativeHlawka330Band3Box0130_7.Valid model_relativeHlawka330Band3Box0130 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0130) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 false true) leaf_relativeHlawka330Band3Box0130_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0130_8_valid : leaf_relativeHlawka330Band3Box0130_8.Valid model_relativeHlawka330Band3Box0130 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0130) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka330Band3Box0130_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0130_9_valid : leaf_relativeHlawka330Band3Box0130_9.Valid model_relativeHlawka330Band3Box0130 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0130) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band3Box0130_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0130_10_valid : leaf_relativeHlawka330Band3Box0130_10.Valid model_relativeHlawka330Band3Box0130 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0130) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band3Box0130_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0130_11_valid : leaf_relativeHlawka330Band3Box0130_11.Valid model_relativeHlawka330Band3Box0130 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0130) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 1 true false) leaf_relativeHlawka330Band3Box0130_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0130_12_valid : leaf_relativeHlawka330Band3Box0130_12.Valid model_relativeHlawka330Band3Box0130 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true false).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0130) (R:=((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true false).bisect 2 false false).bisect 2 true false) leaf_relativeHlawka330Band3Box0130_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0130_13_valid : leaf_relativeHlawka330Band3Box0130_13.Valid model_relativeHlawka330Band3Box0130 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0130) (R:=((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true false).bisect 2 false false).bisect 2 true true) leaf_relativeHlawka330Band3Box0130_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0130_14_valid : leaf_relativeHlawka330Band3Box0130_14.Valid model_relativeHlawka330Band3Box0130 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0130) (R:=(((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka330Band3Box0130_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0130_15_valid : leaf_relativeHlawka330Band3Box0130_15.Valid model_relativeHlawka330Band3Box0130 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0130) (R:=((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true false) leaf_relativeHlawka330Band3Box0130_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0130_16_valid : leaf_relativeHlawka330Band3Box0130_16.Valid model_relativeHlawka330Band3Box0130 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0130) (R:=((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true true) leaf_relativeHlawka330Band3Box0130_16 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0130_17_valid : leaf_relativeHlawka330Band3Box0130_17.Valid model_relativeHlawka330Band3Box0130 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0130) (R:=(((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka330Band3Box0130_17 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0130_18_valid : leaf_relativeHlawka330Band3Box0130_18.Valid model_relativeHlawka330Band3Box0130 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0130) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false) leaf_relativeHlawka330Band3Box0130_18 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0130_19_valid : leaf_relativeHlawka330Band3Box0130_19.Valid model_relativeHlawka330Band3Box0130 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0130) (R:=((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 2 false false).bisect 2 true false) leaf_relativeHlawka330Band3Box0130_19 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0130_20_valid : leaf_relativeHlawka330Band3Box0130_20.Valid model_relativeHlawka330Band3Box0130 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0130) (R:=((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 2 false false).bisect 2 true true) leaf_relativeHlawka330Band3Box0130_20 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0130_21_valid : leaf_relativeHlawka330Band3Box0130_21.Valid model_relativeHlawka330Band3Box0130 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0130) (R:=(((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka330Band3Box0130_21 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0130_22_valid : leaf_relativeHlawka330Band3Box0130_22.Valid model_relativeHlawka330Band3Box0130 ((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0130) (R:=(((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band3Box0130_22 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0130_23_valid : leaf_relativeHlawka330Band3Box0130_23.Valid model_relativeHlawka330Band3Box0130 ((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0130) (R:=(((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false false) leaf_relativeHlawka330Band3Box0130_23 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0130_24_valid : leaf_relativeHlawka330Band3Box0130_24.Valid model_relativeHlawka330Band3Box0130 (((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0130) (R:=((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false) leaf_relativeHlawka330Band3Box0130_24 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0130_25_valid : leaf_relativeHlawka330Band3Box0130_25.Valid model_relativeHlawka330Band3Box0130 ((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0130) (R:=(((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 true false) leaf_relativeHlawka330Band3Box0130_25 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0130_26_valid : leaf_relativeHlawka330Band3Box0130_26.Valid model_relativeHlawka330Band3Box0130 ((((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0130) (R:=(((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 false false).bisect 1 false false) leaf_relativeHlawka330Band3Box0130_26 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0130_27_valid : leaf_relativeHlawka330Band3Box0130_27.Valid model_relativeHlawka330Band3Box0130 ((((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0130) (R:=(((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 false false).bisect 1 false true) leaf_relativeHlawka330Band3Box0130_27 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0130_28_valid : leaf_relativeHlawka330Band3Box0130_28.Valid model_relativeHlawka330Band3Box0130 (((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0130) (R:=((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 false true) leaf_relativeHlawka330Band3Box0130_28 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0130_29_valid : leaf_relativeHlawka330Band3Box0130_29.Valid model_relativeHlawka330Band3Box0130 (((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0130) (R:=((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka330Band3Box0130_29 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0130_30_valid : leaf_relativeHlawka330Band3Box0130_30.Valid model_relativeHlawka330Band3Box0130 ((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0130) (R:=(((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true false).bisect 2 false false) leaf_relativeHlawka330Band3Box0130_30 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0130_31_valid : leaf_relativeHlawka330Band3Box0130_31.Valid model_relativeHlawka330Band3Box0130 (((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true false).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0130) (R:=((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true false).bisect 2 false true).bisect 2 true false) leaf_relativeHlawka330Band3Box0130_31 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0130_32_valid : leaf_relativeHlawka330Band3Box0130_32.Valid model_relativeHlawka330Band3Box0130 ((((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 0 false false).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0130) (R:=(((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 0 false false).bisect 1 true false).bisect 1 false false) leaf_relativeHlawka330Band3Box0130_32 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0130_33_valid : leaf_relativeHlawka330Band3Box0130_33.Valid model_relativeHlawka330Band3Box0130 ((((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 0 false false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0130) (R:=(((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 0 false false).bisect 1 true false).bisect 1 false true) leaf_relativeHlawka330Band3Box0130_33 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0130_34_valid : leaf_relativeHlawka330Band3Box0130_34.Valid model_relativeHlawka330Band3Box0130 (((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0130) (R:=((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka330Band3Box0130_34 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0130_35_valid : leaf_relativeHlawka330Band3Box0130_35.Valid model_relativeHlawka330Band3Box0130 ((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0130) (R:=(((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 0 false true) leaf_relativeHlawka330Band3Box0130_35 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0130_36_valid : leaf_relativeHlawka330Band3Box0130_36.Valid model_relativeHlawka330Band3Box0130 (((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0130) (R:=((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka330Band3Box0130_36 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0130_37_valid : leaf_relativeHlawka330Band3Box0130_37.Valid model_relativeHlawka330Band3Box0130 (((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0130) (R:=((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band3Box0130_37 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0130_38_valid : leaf_relativeHlawka330Band3Box0130_38.Valid model_relativeHlawka330Band3Box0130 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0130) (R:=((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true true) leaf_relativeHlawka330Band3Box0130_38 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0130_39_valid : leaf_relativeHlawka330Band3Box0130_39.Valid model_relativeHlawka330Band3Box0130 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0130) (R:=(((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka330Band3Box0130_39 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0130_40_valid : leaf_relativeHlawka330Band3Box0130_40.Valid model_relativeHlawka330Band3Box0130 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0130) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true true) leaf_relativeHlawka330Band3Box0130_40 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0130_41_valid : leaf_relativeHlawka330Band3Box0130_41.Valid model_relativeHlawka330Band3Box0130 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0130) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka330Band3Box0130_41 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0130_42_valid : leaf_relativeHlawka330Band3Box0130_42.Valid model_relativeHlawka330Band3Box0130 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0130) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka330Band3Box0130_42 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0130_43_valid : leaf_relativeHlawka330Band3Box0130_43.Valid model_relativeHlawka330Band3Box0130 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0130) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false) leaf_relativeHlawka330Band3Box0130_43 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0130_44_valid : leaf_relativeHlawka330Band3Box0130_44.Valid model_relativeHlawka330Band3Box0130 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true true).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0130) (R:=(((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true true).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka330Band3Box0130_44 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0130_45_valid : leaf_relativeHlawka330Band3Box0130_45.Valid model_relativeHlawka330Band3Box0130 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true true).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0130) (R:=(((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true true).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka330Band3Box0130_45 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0130_46_valid : leaf_relativeHlawka330Band3Box0130_46.Valid model_relativeHlawka330Band3Box0130 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0130) (R:=(((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 2 false false) leaf_relativeHlawka330Band3Box0130_46 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0130_47_valid : leaf_relativeHlawka330Band3Box0130_47.Valid model_relativeHlawka330Band3Box0130 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0130) (R:=(((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 2 false true) leaf_relativeHlawka330Band3Box0130_47 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0130_48_valid : leaf_relativeHlawka330Band3Box0130_48.Valid model_relativeHlawka330Band3Box0130 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0130) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 1 true false) leaf_relativeHlawka330Band3Box0130_48 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0130_49_valid : leaf_relativeHlawka330Band3Box0130_49.Valid model_relativeHlawka330Band3Box0130 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 1 true true).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0130) (R:=(((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 1 true true).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka330Band3Box0130_49 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0130_50_valid : leaf_relativeHlawka330Band3Box0130_50.Valid model_relativeHlawka330Band3Box0130 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 1 true true).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0130) (R:=(((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 1 true true).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka330Band3Box0130_50 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0130_51_valid : leaf_relativeHlawka330Band3Box0130_51.Valid model_relativeHlawka330Band3Box0130 ((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0130) (R:=(((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false false) leaf_relativeHlawka330Band3Box0130_51 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0130_52_valid : leaf_relativeHlawka330Band3Box0130_52.Valid model_relativeHlawka330Band3Box0130 ((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0130) (R:=(((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka330Band3Box0130_52 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0130_53_valid : leaf_relativeHlawka330Band3Box0130_53.Valid model_relativeHlawka330Band3Box0130 (((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0130) (R:=((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka330Band3Box0130_53 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0130_54_valid : leaf_relativeHlawka330Band3Box0130_54.Valid model_relativeHlawka330Band3Box0130 ((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 1 true true).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0130) (R:=(((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 1 true true).bisect 0 true false).bisect 2 false false) leaf_relativeHlawka330Band3Box0130_54 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0130_55_valid : leaf_relativeHlawka330Band3Box0130_55.Valid model_relativeHlawka330Band3Box0130 ((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 1 true true).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0130) (R:=(((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 1 true true).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka330Band3Box0130_55 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0130_56_valid : leaf_relativeHlawka330Band3Box0130_56.Valid model_relativeHlawka330Band3Box0130 (((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0130) (R:=((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka330Band3Box0130_56 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0130_57_valid : leaf_relativeHlawka330Band3Box0130_57.Valid model_relativeHlawka330Band3Box0130 (((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0130) (R:=((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band3Box0130_57 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0130_58_valid : leaf_relativeHlawka330Band3Box0130_58.Valid model_relativeHlawka330Band3Box0130 ((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 2 false false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0130) (R:=(((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 2 false false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band3Box0130_58 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0130_59_valid : leaf_relativeHlawka330Band3Box0130_59.Valid model_relativeHlawka330Band3Box0130 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0130) (R:=((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 2 false false).bisect 2 true true) leaf_relativeHlawka330Band3Box0130_59 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0130_60_valid : leaf_relativeHlawka330Band3Box0130_60.Valid model_relativeHlawka330Band3Box0130 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0130) (R:=(((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 2 false true) leaf_relativeHlawka330Band3Box0130_60 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0130_61_valid : leaf_relativeHlawka330Band3Box0130_61.Valid model_relativeHlawka330Band3Box0130 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0130) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band3Box0130_61 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0130_62_valid : leaf_relativeHlawka330Band3Box0130_62.Valid model_relativeHlawka330Band3Box0130 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0130) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 2 true true) leaf_relativeHlawka330Band3Box0130_62 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0130_63_valid : leaf_relativeHlawka330Band3Box0130_63.Valid model_relativeHlawka330Band3Box0130 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0130) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka330Band3Box0130_63 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0130_64_valid : leaf_relativeHlawka330Band3Box0130_64.Valid model_relativeHlawka330Band3Box0130 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0130) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka330Band3Box0130_64 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0130_65_valid : leaf_relativeHlawka330Band3Box0130_65.Valid model_relativeHlawka330Band3Box0130 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0130) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka330Band3Box0130_65 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0130_66_valid : leaf_relativeHlawka330Band3Box0130_66.Valid model_relativeHlawka330Band3Box0130 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true true).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0130) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true true).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka330Band3Box0130_66 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0130_67_valid : leaf_relativeHlawka330Band3Box0130_67.Valid model_relativeHlawka330Band3Box0130 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true true).bisect 0 false false).bisect 2 false true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0130) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true true).bisect 0 false false).bisect 2 false true).bisect 0 true false).bisect 1 false false) leaf_relativeHlawka330Band3Box0130_67 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0130_68_valid : leaf_relativeHlawka330Band3Box0130_68.Valid model_relativeHlawka330Band3Box0130 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true true).bisect 0 false false).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0130) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true true).bisect 0 false false).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band3Box0130_68 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0130_69_valid : leaf_relativeHlawka330Band3Box0130_69.Valid model_relativeHlawka330Band3Box0130 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true true).bisect 0 false false).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0130) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true true).bisect 0 false false).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band3Box0130_69 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0130_70_valid : leaf_relativeHlawka330Band3Box0130_70.Valid model_relativeHlawka330Band3Box0130 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true true).bisect 0 false false).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0130) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true true).bisect 0 false false).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka330Band3Box0130_70 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0130_71_valid : leaf_relativeHlawka330Band3Box0130_71.Valid model_relativeHlawka330Band3Box0130 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0130) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true true).bisect 0 false true) leaf_relativeHlawka330Band3Box0130_71 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0130 : tree_relativeHlawka330Band3Box0130.Valid model_relativeHlawka330Band3Box0130 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0130_0_valid,leaf_relativeHlawka330Band3Box0130_1_valid⟩,⟨leaf_relativeHlawka330Band3Box0130_2_valid,leaf_relativeHlawka330Band3Box0130_3_valid⟩⟩,leaf_relativeHlawka330Band3Box0130_4_valid⟩,⟨⟨leaf_relativeHlawka330Band3Box0130_5_valid,leaf_relativeHlawka330Band3Box0130_6_valid⟩,leaf_relativeHlawka330Band3Box0130_7_valid⟩⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0130_8_valid,leaf_relativeHlawka330Band3Box0130_9_valid⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0130_10_valid,⟨⟨leaf_relativeHlawka330Band3Box0130_11_valid,⟨⟨⟨leaf_relativeHlawka330Band3Box0130_12_valid,leaf_relativeHlawka330Band3Box0130_13_valid⟩,leaf_relativeHlawka330Band3Box0130_14_valid⟩,⟨⟨leaf_relativeHlawka330Band3Box0130_15_valid,leaf_relativeHlawka330Band3Box0130_16_valid⟩,leaf_relativeHlawka330Band3Box0130_17_valid⟩⟩⟩,⟨leaf_relativeHlawka330Band3Box0130_18_valid,⟨⟨⟨leaf_relativeHlawka330Band3Box0130_19_valid,leaf_relativeHlawka330Band3Box0130_20_valid⟩,leaf_relativeHlawka330Band3Box0130_21_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band3Box0130_22_valid,⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0130_23_valid,⟨leaf_relativeHlawka330Band3Box0130_24_valid,⟨leaf_relativeHlawka330Band3Box0130_25_valid,⟨⟨leaf_relativeHlawka330Band3Box0130_26_valid,leaf_relativeHlawka330Band3Box0130_27_valid⟩,leaf_relativeHlawka330Band3Box0130_28_valid⟩⟩⟩⟩,leaf_relativeHlawka330Band3Box0130_29_valid⟩,⟨⟨leaf_relativeHlawka330Band3Box0130_30_valid,⟨leaf_relativeHlawka330Band3Box0130_31_valid,⟨⟨⟨leaf_relativeHlawka330Band3Box0130_32_valid,leaf_relativeHlawka330Band3Box0130_33_valid⟩,leaf_relativeHlawka330Band3Box0130_34_valid⟩,leaf_relativeHlawka330Band3Box0130_35_valid⟩⟩⟩,leaf_relativeHlawka330Band3Box0130_36_valid⟩⟩,leaf_relativeHlawka330Band3Box0130_37_valid⟩⟩,leaf_relativeHlawka330Band3Box0130_38_valid⟩,leaf_relativeHlawka330Band3Box0130_39_valid⟩⟩⟩⟩⟩,leaf_relativeHlawka330Band3Box0130_40_valid⟩,leaf_relativeHlawka330Band3Box0130_41_valid⟩,leaf_relativeHlawka330Band3Box0130_42_valid⟩,⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0130_43_valid,⟨⟨leaf_relativeHlawka330Band3Box0130_44_valid,leaf_relativeHlawka330Band3Box0130_45_valid⟩,⟨leaf_relativeHlawka330Band3Box0130_46_valid,leaf_relativeHlawka330Band3Box0130_47_valid⟩⟩⟩,⟨leaf_relativeHlawka330Band3Box0130_48_valid,⟨⟨leaf_relativeHlawka330Band3Box0130_49_valid,leaf_relativeHlawka330Band3Box0130_50_valid⟩,⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0130_51_valid,leaf_relativeHlawka330Band3Box0130_52_valid⟩,leaf_relativeHlawka330Band3Box0130_53_valid⟩,⟨⟨leaf_relativeHlawka330Band3Box0130_54_valid,leaf_relativeHlawka330Band3Box0130_55_valid⟩,leaf_relativeHlawka330Band3Box0130_56_valid⟩⟩,leaf_relativeHlawka330Band3Box0130_57_valid⟩,leaf_relativeHlawka330Band3Box0130_58_valid⟩,leaf_relativeHlawka330Band3Box0130_59_valid⟩,leaf_relativeHlawka330Band3Box0130_60_valid⟩⟩⟩⟩,leaf_relativeHlawka330Band3Box0130_61_valid⟩,leaf_relativeHlawka330Band3Box0130_62_valid⟩,leaf_relativeHlawka330Band3Box0130_63_valid⟩,leaf_relativeHlawka330Band3Box0130_64_valid⟩⟩⟩,leaf_relativeHlawka330Band3Box0130_65_valid⟩,⟨⟨leaf_relativeHlawka330Band3Box0130_66_valid,⟨⟨leaf_relativeHlawka330Band3Box0130_67_valid,⟨leaf_relativeHlawka330Band3Box0130_68_valid,leaf_relativeHlawka330Band3Box0130_69_valid⟩⟩,leaf_relativeHlawka330Band3Box0130_70_valid⟩⟩,leaf_relativeHlawka330Band3Box0130_71_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0130 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(139/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0130.orders model_relativeHlawka330Band3Box0130.signs := by
    simpa only [model_relativeHlawka330Band3Box0130,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0130.orders model_relativeHlawka330Band3Box0130.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0130.orders model_relativeHlawka330Band3Box0130.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0130.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0130_0_valid
    · exact cap_relativeHlawka330Band3Box0130_1_valid
    · exact cap_relativeHlawka330Band3Box0130_2_valid
    · exact cap_relativeHlawka330Band3Box0130_3_valid
    · exact cap_relativeHlawka330Band3Box0130_4_valid
    · exact cap_relativeHlawka330Band3Box0130_5_valid
    · exact cap_relativeHlawka330Band3Box0130_6_valid
    · exact cap_relativeHlawka330Band3Box0130_7_valid
    · exact cap_relativeHlawka330Band3Box0130_8_valid
    · exact cap_relativeHlawka330Band3Box0130_9_valid
    · exact cap_relativeHlawka330Band3Box0130_10_valid
    · exact cap_relativeHlawka330Band3Box0130_11_valid
    · exact cap_relativeHlawka330Band3Box0130_12_valid
    · exact cap_relativeHlawka330Band3Box0130_13_valid
    · exact cap_relativeHlawka330Band3Box0130_14_valid
    · exact cap_relativeHlawka330Band3Box0130_15_valid
    · exact cap_relativeHlawka330Band3Box0130_16_valid
    · exact cap_relativeHlawka330Band3Box0130_17_valid
    · exact cap_relativeHlawka330Band3Box0130_18_valid
    · exact cap_relativeHlawka330Band3Box0130_19_valid
    · exact cap_relativeHlawka330Band3Box0130_20_valid
    · exact cap_relativeHlawka330Band3Box0130_21_valid
    · exact cap_relativeHlawka330Band3Box0130_22_valid
    · exact cap_relativeHlawka330Band3Box0130_23_valid
    · exact cap_relativeHlawka330Band3Box0130_24_valid
    · exact cap_relativeHlawka330Band3Box0130_25_valid
    · exact cap_relativeHlawka330Band3Box0130_26_valid
    · exact cap_relativeHlawka330Band3Box0130_27_valid
    · exact cap_relativeHlawka330Band3Box0130_28_valid
    · exact cap_relativeHlawka330Band3Box0130_29_valid
    · exact cap_relativeHlawka330Band3Box0130_30_valid
    · exact cap_relativeHlawka330Band3Box0130_31_valid
    · exact cap_relativeHlawka330Band3Box0130_32_valid
    · exact cap_relativeHlawka330Band3Box0130_33_valid
    · exact cap_relativeHlawka330Band3Box0130_34_valid
    · exact cap_relativeHlawka330Band3Box0130_35_valid
    · exact cap_relativeHlawka330Band3Box0130_36_valid
    · exact cap_relativeHlawka330Band3Box0130_37_valid
    · exact cap_relativeHlawka330Band3Box0130_38_valid
    · exact cap_relativeHlawka330Band3Box0130_39_valid
    · exact cap_relativeHlawka330Band3Box0130_40_valid
    · exact cap_relativeHlawka330Band3Box0130_41_valid
    · exact cap_relativeHlawka330Band3Box0130_42_valid
    · exact cap_relativeHlawka330Band3Box0130_43_valid
    · exact cap_relativeHlawka330Band3Box0130_44_valid
    · exact cap_relativeHlawka330Band3Box0130_45_valid
    · exact cap_relativeHlawka330Band3Box0130_46_valid
    · exact cap_relativeHlawka330Band3Box0130_47_valid
    · exact cap_relativeHlawka330Band3Box0130_48_valid
    · exact cap_relativeHlawka330Band3Box0130_49_valid
  have hExtra : model_relativeHlawka330Band3Box0130.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0130.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0130,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0130.signs i (model_relativeHlawka330Band3Box0130.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0130 p (69/20 : ℝ) (139/40:ℚ) (139/99:ℚ) supportGridRelative139d40n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative139d40n64,support_relativeHlawka330Band3Box0130,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0130 valid_relativeHlawka330Band3Box0130
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (69/20 : ℝ)≤p) (hb : p≤(139/40 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]]]
    let E : Fin 1 → Prop := ![((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band3Box0130 p ha hb X h he ht

#print axioms solution
