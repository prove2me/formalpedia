-- Prove2me | solution 1 for Hlawka330.b2r69
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:33:28.123271+00:00
-- url     : https://prove2.me/submissions/1268ed66-6b1f-4e67-b1a5-05d2d9704e57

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

def gridExponentsRelative441d128n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10220848959223, 10220848959226), (10443091807467, 10443091807470), (10666716022221, 10666716022224),
  (10891709379293, 10891709379296), (11118059941405, 11118059941408), (11345756047389, 11345756047392), (11574786301933, 11574786301936),
  (11805139565846, 11805139565849), (12036804946821, 12036804946824), (12269771790639, 12269771790642), (12504029672814, 12504029672817),
  (12739568390629, 12739568390632), (12976377955557, 12976377955560), (13214448586033, 13214448586036), (13453770700557, 13453770700560),
  (13694334911119, 13694334911122), (13936132016912, 13936132016915), (14179152998332, 14179152998335), (14423389011230, 14423389011233),
  (14668831381429, 14668831381432), (14915471599463, 14915471599466), (15163301315541, 15163301315544), (15412312334734, 15412312334737),
  (15662496612339, 15662496612342), (15913846249454, 15913846249457), (16166353488722, 16166353488725), (16420010710241, 16420010710244),
  (16674810427648, 16674810427651), (16930745284344, 16930745284347), (17187808049874, 17187808049877), (17445991616440, 17445991616443),
  (17705288995548, 17705288995551), (17965693314783, 17965693314786), (18227197814699, 18227197814702), (18489795845827, 18489795845830),
  (18753480865791, 18753480865794), (19018246436524, 19018246436527), (19284086221593, 19284086221596), (19550993983604, 19550993983607),
  (19818963581711, 19818963581714), (20087988969205, 20087988969208), (20358064191183, 20358064191186), (20629183382304, 20629183382307),
  (20901340764611, 20901340764614), (21174530645437, 21174530645440), (21448747415365, 21448747415368), (21723985546272, 21723985546275),
  (22000239589422, 22000239589425), (22277504173627, 22277504173630), (22555774003467, 22555774003470), (22835043857565, 22835043857568),
  (23115308586913, 23115308586916), (23396563113255, 23396563113258), (23678802427517, 23678802427520), (23962021588282, 23962021588285),
  (24246215720321, 24246215720324), (24531380013155, 24531380013158), (24817509719667, 24817509719670), (25104600154759, 25104600154762),
  (25392646694037, 25392646694040), (25681644772542, 25681644772545), (25971589883521, 25971589883524), (26262477577220, 26262477577223),
  (26554303459725, 26554303459728)
]

def supportGridRelative441d128n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative441d128n64[i.val]!⟩

theorem supportGridValidRelative441d128n64 : supportGridRelative441d128n64.Valid (441/313:ℚ) (441/313:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (1101/320 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (89274762469/400000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1529854960209/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (489274762469/400000000000 : ℝ) ^ (1101/320 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(489274762469/400000000000:ℚ)) (y:=(2:ℚ)) (p:=(1101/320:ℚ)) ⟨489274762469, 400000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6880862010967/5000000000000 : ℝ) ^ (1101/320 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6880862010967/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(1101/320:ℚ)) ⟨6880862010967, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (1101/320 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(78017801/62390000:ℚ),(13260588921/6239000000:ℚ),(361943/500000:ℚ),(89274762469/400000000000:ℚ),(1529854960209/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band2Box0690_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000002577/5000000000000:ℚ),(181609/100000000:ℚ),(181609/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0690_0_valid : cap_relativeHlawka330Band2Box0690_0.Valid (1101/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0690_0) (p:=(1101/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3906393763/5000000000000:ℚ)⟩,⟨(3906393763/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3906393763/5000000000000:ℚ),(3906393763/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0690_1 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000002577/5000000000000:ℚ),(16731/50000000:ℚ),(181609/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0690_1_valid : cap_relativeHlawka330Band2Box0690_1.Valid (1101/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0690_1) (p:=(1101/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3906393763/5000000000000:ℚ)⟩,⟨(719572711/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(719572711/10000000000000:ℚ),(3906393763/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0690_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(62488425971/62500000000:ℚ),(329757/100000000:ℚ),(227/125000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0690_2_valid : cap_relativeHlawka330Band2Box0690_2.Valid (1101/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0690_2) (p:=(1101/320:ℚ)) (caps:=![⟨(719572711/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(719572711/10000000000000:ℚ),(3906393763/5000000000000:ℚ)⟩,⟨(3906393763/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3906393763/5000000000000:ℚ),(3906393763/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0690_3 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(4999074077577/5000000000000:ℚ),(329757/100000000:ℚ),(1673/5000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0690_3_valid : cap_relativeHlawka330Band2Box0690_3.Valid (1101/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0690_3) (p:=(1101/320:ℚ)) (caps:=![⟨(719572711/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(719572711/10000000000000:ℚ),(719572711/10000000000000:ℚ)⟩,⟨(3906393763/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3906393763/5000000000000:ℚ),(719572711/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0690_4 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(999629651161/1000000000000:ℚ),(16487/5000000:ℚ),(16487/5000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0690_4_valid : cap_relativeHlawka330Band2Box0690_4.Valid (1101/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0690_4) (p:=(1101/320:ℚ)) (caps:=![⟨(719572711/10000000000000:ℚ),(719572711/10000000000000:ℚ)⟩,⟨(719572711/10000000000000:ℚ),(3906393763/5000000000000:ℚ)⟩,⟨(3906393763/5000000000000:ℚ),(719572711/10000000000000:ℚ)⟩,⟨(3906393763/5000000000000:ℚ),(3906393763/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0690_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2494989836257/2500000000000:ℚ),(892431/50000000:ℚ),(181509/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0690_5_valid : cap_relativeHlawka330Band2Box0690_5.Valid (1101/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0690_5) (p:=(1101/320:ℚ)) (caps:=![⟨(3906393763/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3906393763/5000000000000:ℚ),(3906393763/5000000000000:ℚ)⟩,⟨(662715873/78125000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(662715873/78125000000:ℚ),(3906393763/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0690_6 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2494989836257/2500000000000:ℚ),(181509/100000000:ℚ),(892431/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0690_6_valid : cap_relativeHlawka330Band2Box0690_6.Valid (1101/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0690_6) (p:=(1101/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(3906393763/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(662715873/78125000000:ℚ)⟩,⟨(3906393763/5000000000000:ℚ),(3906393763/5000000000000:ℚ)⟩,⟨(3906393763/5000000000000:ℚ),(662715873/78125000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0690_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000002577/5000000000000:ℚ),(245809/25000000:ℚ),(181609/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0690_7_valid : cap_relativeHlawka330Band2Box0690_7.Valid (1101/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0690_7) (p:=(1101/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3906393763/5000000000000:ℚ)⟩,⟨(662715873/78125000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(662715873/78125000000:ℚ),(3906393763/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0690_8 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2494989836257/2500000000000:ℚ),(892431/50000000:ℚ),(491347/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0690_8_valid : cap_relativeHlawka330Band2Box0690_8.Valid (1101/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0690_8) (p:=(1101/320:ℚ)) (caps:=![⟨(3906393763/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3906393763/5000000000000:ℚ),(662715873/78125000000:ℚ)⟩,⟨(662715873/78125000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(662715873/78125000000:ℚ),(662715873/78125000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0690_9 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(245809/25000000:ℚ),(245809/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0690_9_valid : cap_relativeHlawka330Band2Box0690_9.Valid (1101/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0690_9) (p:=(1101/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(662715873/78125000000:ℚ)⟩,⟨(662715873/78125000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(662715873/78125000000:ℚ),(662715873/78125000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0690_10 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2494989836257/2500000000000:ℚ),(491347/50000000:ℚ),(892431/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0690_10_valid : cap_relativeHlawka330Band2Box0690_10.Valid (1101/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0690_10) (p:=(1101/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(3906393763/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(662715873/78125000000:ℚ)⟩,⟨(662715873/78125000000:ℚ),(3906393763/5000000000000:ℚ)⟩,⟨(662715873/78125000000:ℚ),(662715873/78125000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band2Box0690 : ChartReplay 64 105 11 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative441d128n64 (by decide) (441/313:ℚ) 512479359626375171553011488318466581953662985450223177319862522415653125923473714359944048474178615544903279884713787110225174081458764026062651019126360013158633346934766806964981866001664578003387818396646738288922058863548958536364344289191072007802440863118596057226839770351544153139219242850394709353374224232410441918702921931857185468754285542172852478977839262656226936723305962689045934060519086916967938006438476915274457685240572130307413531726328109429492303210973102284412828698572390261850256706939424140125606338501557718954507420419817796678344974327563176601853471503794652803878537751846582714214979033196477946217432299620900934016799216960729289964881629922425674318939624778883853558556588328453827913403140261538003858161053986917434518723763378367291502910054119520525764716894386605905019133529612528138943124510406214014944890764967711885584172080812967421414896328824480464904753613337781090245683431913569020701073548071905380109345516285770236535954130496280859876296679478697278616803896569329912854783004650949764763805233407713762299898248121838563659006163115387218360605985259867539128010444845650325995696897007910795086987723846228309323235993946094348011696587309764883223614558808192550704626475576791718890197083034696904852879345281677177838822611528249361282056409927402451643016210381276990601764056169127695445739465078253913341483288734144737486898803232484515760819321305600179630371895008616728580079455874854716488290389784090510874565885013038925970952073733370144228277413337002350491061322654162785179622253822456879271216516300184770760980234514791200438636398216278886104421116029585146344902606601301929112227492614412215971057469210123883870785754229108658100174523922954276813593349025726032323372709247077590589097081283416806005271224792327150732687591957587006543284254999407812181524447685893241447095782933202582130452453019871479328200640872163490765969133176164325810531797045545746583457871806099531555672488455036441200711501360929994960441219315004143407794522029051539803254358435784418306828863567343391285336336510292387165089358343554402666251634691163314918621528154892607363777258518876686518610502814212849619306738826867004195086419943510394562918326021523577281958026152476166755170574195971935363378117188020400115642664001964364672759057088289004668637926623377367737076102110723394151334415142559200924660799855599687901322459246889809817407891965117492875797720527039717979863921708472982002198809381479893123991135559744192351127906441551503875168312763185973130006659774918266787104174377698178373093516478004555106551111988209483047619603953347036901059485074091813168532777038059098603876258532276965873762207009289696333418821093688973 j.val
  caps := ![cap_relativeHlawka330Band2Box0690_0,cap_relativeHlawka330Band2Box0690_1,cap_relativeHlawka330Band2Box0690_2,cap_relativeHlawka330Band2Box0690_3,cap_relativeHlawka330Band2Box0690_4,cap_relativeHlawka330Band2Box0690_5,cap_relativeHlawka330Band2Box0690_6,cap_relativeHlawka330Band2Box0690_7,cap_relativeHlawka330Band2Box0690_8,cap_relativeHlawka330Band2Box0690_9,cap_relativeHlawka330Band2Box0690_10]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0690_0 : ReplayLeaf 105 11 := (decodeReplayLeaf 16 3908355259847250750284699973681874874257066011829633684579230979562889481918582224663380858412148251155548500199759741590389600667881776701221283933309644242251035924902224825864725085243152060623432949319112544552985735197391426378830892101497088 (-7021238630248207887570003/1559750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0690_1 : ReplayLeaf 105 11 := (decodeReplayLeaf 16 3908410427247910012132253617960850824847481797835363746402676317227161941095053331377188070738819345840178495631730193075746707171504399049722495888054863405573327662265593696272084483781578775148144742150331978584971294895365625339325867394822400 (-7021337654386039200870003/1559750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0690_2 : ReplayLeaf 105 11 := (decodeReplayLeaf 16 3908552148601540508730473798698962736271617125433146259041662721316545330099906192382309731111409658672328369395365045047244029869099905096839627804488839422009917343299372026260627044870940260705922879393068979595968933693078434930087582419398785 (-7021592244506636368889517/1559750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0690_3 : ReplayLeaf 105 11 := (decodeReplayLeaf 16 3908993618041473200658821881849045037689933205030114690322275477670774154234065051171516149395848361138305887210330488826247058603693106648879179388492081914244242097648265431998225240369281317897894910826092456757204194792834170995509958123184259 (-7022385220955628816435957/1559750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0690_4 : ReplayLeaf 105 11 := (decodeReplayLeaf 16 3909566468203279221517228990008713480845437260888384241443998984617176361437717839910051956893966956519198843729594662821489305964827318614787594445607735117721408026776985318585064598627282531044997761981305706566152868433080471797007214596550916 (-1404682904308853388535683/311950000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0690_5 : ReplayLeaf 105 11 := (decodeReplayLeaf 16 3909495828925380645961797935942103478636148915743568865449206663527499410965293708820645078073549398728759120853836807786035375006008816684882035311759929300012084298415324237216509604607848241057964275620160356138469748501376542780233992484385024 (-3511643786103873025986477/779875000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0690_6 : ReplayLeaf 105 11 := (decodeReplayLeaf 16 3909500699701548405854209207146622460225007683894526987836377395228736666979961235842713225771668979948975223397724183982168627257443810037775124225065576280358688931090150168943300098321716914849627481520787705634836321105682149462393708625228032 (-1755824043534095861020737/389937500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0690_7 : ReplayLeaf 105 11 := (decodeReplayLeaf 16 3909383879214316385992724037902663700230632826517495683879974625984714991990747488526386575636011673280681753367000915384862785189656089897486043028856120163501011773318990645981962537140373525830953647361277567142009307229849756010530444311228672 (-1755771592480083171073977/389937500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0690_8 : ReplayLeaf 105 11 := (decodeReplayLeaf 16 3909565973311583113014564053304883463374165090287729324511905565355853056905772042323561044710942274269601938994002533371583044585681001392900534651905972845003669329754274958739641975598395269506851608364278019985879357034215934566979570672853122 (-7023413542757340532977951/1559750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0690_9 : ReplayLeaf 105 11 := (decodeReplayLeaf 16 3909460769755745419268725150091553614847656423162305169806997725961670385748276937621557776131385530234327134896480458588659762248142109526337203145569105305589327330087754192945574444897523181002649521548306901833902320476675755337271079139074176 (-7023224521869188583179997/1559750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0690_10 : ReplayLeaf 105 11 := (decodeReplayLeaf 16 3909190637030419821764330919066266276961730868525483195923884554782820175103843094353763918155976358277787362862794364218183257784508134774449626542757357518452373804783101711126514009316783532692601260039388732122000415173579562521847191750230144 (-3511369600306261870836477/779875000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0690_11 : ReplayLeaf 105 11 := (decodeReplayLeaf 16 3909009662951202934027628330425024685514600171272389228142061043733713317044664704566278331309525796691001032598473003679876633255141439324262111339010949518981441650085804329579197250113418291299296343192635315834534419550210384613253277440852096 (-280896566434803220473/62390000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0690_12 : ReplayLeaf 105 11 := (decodeReplayLeaf 16 3908966190622731922119420787326869933854211331795423629867669003166729544284037064619703178895396439508978737107382889466272348102134040139914161301612714280286599769394261214978185955066934836632326827461272329705855186546301860237727947948724352 (-3511168025338246483051023/779875000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0690_13 : ReplayLeaf 105 11 := (decodeReplayLeaf 16 3909321106109694413239891628862552028108151183480937133860318024628559378949012690545486877133251970112890131792751499289908417699875964219079205847333133516412664028072143860457751642215256098958345807648395063040495135244001846264652932699877641 (-14045947130266684906827363/3119500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0690_14 : ReplayLeaf 105 11 := (decodeReplayLeaf 16 3908365313962762773351680507965851003321337916295618188054262617153901487577755221083536224532463904609734763370330364780002159306694926369326207471763745599973202742868891817535509377881251702278573407228497211565791157489252197294349844397125897 (-14042513099435859754228539/3119500000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0690 : ChartTree 105 11 :=
  .split 2 true
    (.split 1 true
      (.split 0 false
        (.split 0 true
          (.split 2 false
            (.split 1 false
              (.split 2 false
                (.leaf leaf_relativeHlawka330Band2Box0690_0)
                (.split 1 false
                  (.leaf leaf_relativeHlawka330Band2Box0690_1)
                  (.split 0 false
                    (.leaf leaf_relativeHlawka330Band2Box0690_2)
                    (.split 0 true
                      (.leaf leaf_relativeHlawka330Band2Box0690_3)
                      (.leaf leaf_relativeHlawka330Band2Box0690_4)))))
              (.leaf leaf_relativeHlawka330Band2Box0690_5))
            (.split 1 false
              (.leaf leaf_relativeHlawka330Band2Box0690_6)
              (.leaf leaf_relativeHlawka330Band2Box0690_7)))
          (.leaf leaf_relativeHlawka330Band2Box0690_8))
        (.split 1 false
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band2Box0690_9)
            (.leaf leaf_relativeHlawka330Band2Box0690_10))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band2Box0690_11)
            (.leaf leaf_relativeHlawka330Band2Box0690_12))))
      (.leaf leaf_relativeHlawka330Band2Box0690_13))
    (.leaf leaf_relativeHlawka330Band2Box0690_14)

private def supportIndex_relativeHlawka330Band2Box0690 {n : ℕ} (start : ℕ) (h : start+n≤105)
    (j : Fin n) : Fin 105 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band2Box0690_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band2Box0690.support (supportIndex_relativeHlawka330Band2Box0690 0 (by decide) j)).witness).Valid supportGridRelative441d128n64 (441/313:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0690_through105 : ∀ j : Fin 41, ((model_relativeHlawka330Band2Box0690.support (supportIndex_relativeHlawka330Band2Box0690 64 (by decide) j)).witness).Valid supportGridRelative441d128n64 (441/313:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0690 : ∀ j, ((model_relativeHlawka330Band2Box0690.support j).witness).Valid supportGridRelative441d128n64 (441/313:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0690 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0690_through64 a
    rwa [hEq] at hValid
  by_cases ht105 : j.val<105
  · let a : Fin 41 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0690 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0690_through105 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band2Box0690_0_valid : leaf_relativeHlawka330Band2Box0690_0.Valid model_relativeHlawka330Band2Box0690 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0690) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band2Box0690_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0690_1_valid : leaf_relativeHlawka330Band2Box0690_1.Valid model_relativeHlawka330Band2Box0690 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0690) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka330Band2Box0690_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0690_2_valid : leaf_relativeHlawka330Band2Box0690_2.Valid model_relativeHlawka330Band2Box0690 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0690) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band2Box0690_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0690_3_valid : leaf_relativeHlawka330Band2Box0690_3.Valid model_relativeHlawka330Band2Box0690 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0690) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false) leaf_relativeHlawka330Band2Box0690_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0690_4_valid : leaf_relativeHlawka330Band2Box0690_4.Valid model_relativeHlawka330Band2Box0690 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0690) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true true) leaf_relativeHlawka330Band2Box0690_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0690_5_valid : leaf_relativeHlawka330Band2Box0690_5.Valid model_relativeHlawka330Band2Box0690 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0690) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band2Box0690_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0690_6_valid : leaf_relativeHlawka330Band2Box0690_6.Valid model_relativeHlawka330Band2Box0690 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0690) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka330Band2Box0690_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0690_7_valid : leaf_relativeHlawka330Band2Box0690_7.Valid model_relativeHlawka330Band2Box0690 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0690) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false true).bisect 1 false true) leaf_relativeHlawka330Band2Box0690_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0690_8_valid : leaf_relativeHlawka330Band2Box0690_8.Valid model_relativeHlawka330Band2Box0690 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0690) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true true) leaf_relativeHlawka330Band2Box0690_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0690_9_valid : leaf_relativeHlawka330Band2Box0690_9.Valid model_relativeHlawka330Band2Box0690 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0690) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band2Box0690_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0690_10_valid : leaf_relativeHlawka330Band2Box0690_10.Valid model_relativeHlawka330Band2Box0690 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0690) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band2Box0690_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0690_11_valid : leaf_relativeHlawka330Band2Box0690_11.Valid model_relativeHlawka330Band2Box0690 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0690) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band2Box0690_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0690_12_valid : leaf_relativeHlawka330Band2Box0690_12.Valid model_relativeHlawka330Band2Box0690 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0690) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band2Box0690_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0690_13_valid : leaf_relativeHlawka330Band2Box0690_13.Valid model_relativeHlawka330Band2Box0690 (((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0690) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka330Band2Box0690_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0690_14_valid : leaf_relativeHlawka330Band2Box0690_14.Valid model_relativeHlawka330Band2Box0690 ((tailRatioRanges (1/4:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0690) (R:=(tailRatioRanges (1/4:ℚ)).bisect 2 true true) leaf_relativeHlawka330Band2Box0690_14 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0690 : tree_relativeHlawka330Band2Box0690.Valid model_relativeHlawka330Band2Box0690 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0690_0_valid,⟨leaf_relativeHlawka330Band2Box0690_1_valid,⟨leaf_relativeHlawka330Band2Box0690_2_valid,⟨leaf_relativeHlawka330Band2Box0690_3_valid,leaf_relativeHlawka330Band2Box0690_4_valid⟩⟩⟩⟩,leaf_relativeHlawka330Band2Box0690_5_valid⟩,⟨leaf_relativeHlawka330Band2Box0690_6_valid,leaf_relativeHlawka330Band2Box0690_7_valid⟩⟩,leaf_relativeHlawka330Band2Box0690_8_valid⟩,⟨⟨leaf_relativeHlawka330Band2Box0690_9_valid,leaf_relativeHlawka330Band2Box0690_10_valid⟩,⟨leaf_relativeHlawka330Band2Box0690_11_valid,leaf_relativeHlawka330Band2Box0690_12_valid⟩⟩⟩,leaf_relativeHlawka330Band2Box0690_13_valid⟩,leaf_relativeHlawka330Band2Box0690_14_valid⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0690 (p : ℝ) (hpa : (1101/320 : ℝ)≤p) (hpb : p≤(441/128 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (78017801/62390000 : ℝ) (13260588921/6239000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0690.orders model_relativeHlawka330Band2Box0690.signs := by
    simpa only [model_relativeHlawka330Band2Box0690,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0690.orders model_relativeHlawka330Band2Box0690.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0690.orders model_relativeHlawka330Band2Box0690.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0690.caps j).Valid (1101/320 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0690_0_valid
    · exact cap_relativeHlawka330Band2Box0690_1_valid
    · exact cap_relativeHlawka330Band2Box0690_2_valid
    · exact cap_relativeHlawka330Band2Box0690_3_valid
    · exact cap_relativeHlawka330Band2Box0690_4_valid
    · exact cap_relativeHlawka330Band2Box0690_5_valid
    · exact cap_relativeHlawka330Band2Box0690_6_valid
    · exact cap_relativeHlawka330Band2Box0690_7_valid
    · exact cap_relativeHlawka330Band2Box0690_8_valid
    · exact cap_relativeHlawka330Band2Box0690_9_valid
    · exact cap_relativeHlawka330Band2Box0690_10_valid
  have hExtra : model_relativeHlawka330Band2Box0690.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0690.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0690,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0690.signs i (model_relativeHlawka330Band2Box0690.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0690 p (1101/320 : ℝ) (441/128:ℚ) (441/313:ℚ) supportGridRelative441d128n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative441d128n64,support_relativeHlawka330Band2Box0690,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0690 valid_relativeHlawka330Band2Box0690
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (1101/320 : ℝ)≤p) (hb : p≤(441/128 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,1,0]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (78017801/62390000 : ℝ) (13260588921/6239000000 : ℝ) (361943/500000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band2Box0690 p ha hb X h he ht

#print axioms solution
