-- Prove2me | solution 1 for Hlawka330.b3r92
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:19:38.10883+00:00
-- url     : https://prove2.me/submissions/78bf3270-82ba-4b5b-9743-0f922c151466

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

def gridExponentsRelative1119d320n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10219510792207, 10219510792210), (10440378329054, 10440378329057), (10662590248365, 10662590248368),
  (10886134484010, 10886134484013), (11110999254549, 11110999254552), (11337173052475, 11337173052478), (11564644634010, 11564644634013),
  (11793403009421, 11793403009424), (12023437433822, 12023437433825), (12254737398426, 12254737398429), (12487292622232, 12487292622235),
  (12721093044106, 12721093044109), (12956128815241, 12956128815244), (13192390291964, 13192390291967), (13429868028891, 13429868028894),
  (13668552772375, 13668552772378), (13908435454265, 13908435454268), (14149507185937, 14149507185940), (14391759252586, 14391759252589),
  (14635183107771, 14635183107774), (14879770368189, 14879770368192), (15125512808676, 15125512808679), (15372402357415, 15372402357418),
  (15620431091342, 15620431091345), (15869591231740, 15869591231743), (16119875140019, 16119875140022), (16371275313651, 16371275313654),
  (16623784382281, 16623784382284), (16877395103981, 16877395103984), (17132100361653, 17132100361656), (17387893159568, 17387893159571),
  (17644766620040, 17644766620043), (17902713980220, 17902713980223), (18161728589014, 18161728589017), (18421803904111, 18421803904114),
  (18682933489122, 18682933489125), (18945111010819, 18945111010822), (19208330236476, 19208330236479), (19472585031302, 19472585031305),
  (19737869355964, 19737869355967), (20004177264196, 20004177264199), (20271502900492, 20271502900495), (20539840497873, 20539840497876),
  (20809184375735, 20809184375738), (21079528937766, 21079528937769), (21350868669928, 21350868669931), (21623198138513, 21623198138516),
  (21896511988259, 21896511988262), (22170804940522, 22170804940525), (22446071791511, 22446071791514), (22722307410582, 22722307410585),
  (22999506738577, 22999506738580), (23277664786223, 23277664786226), (23556776632572, 23556776632575), (23836837423497, 23836837423500),
  (24117842370229, 24117842370232), (24399786747938, 24399786747941), (24682665894357, 24682665894360), (24966475208448, 24966475208451),
  (25251210149102, 25251210149105), (25536866233887, 25536866233890), (25823439037821, 25823439037824), (26110924192184, 26110924192187),
  (26399317383368, 26399317383371)
]

def supportGridRelative1119d320n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative1119d320n64[i.val]!⟩

theorem supportGridValidRelative1119d320n64 : supportGridRelative1119d320n64.Valid (1119/799:ℚ) (1119/799:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (559/160 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (219445601851/1000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (750306466621/5000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (1219445601851/1000000000000 : ℝ) ^ (559/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1219445601851/1000000000000:ℚ)) (y:=(2:ℚ)) (p:=(559/160:ℚ)) ⟨1219445601851, 1000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (1711883618969/1250000000000 : ℝ) ^ (559/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1711883618969/1250000000000:ℚ)) (y:=(3:ℚ)) (p:=(559/160:ℚ)) ⟨1711883618969, 1250000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (559/160 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(113929547/89700000:ℚ),(6741657249/3214250000:ℚ),(727283/1000000:ℚ),(219445601851/1000000000000:ℚ),(750306466621/5000000000000:ℚ)⟩
private def cap_relativeHlawka330Band3Box0920_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2000000000289/2000000000000:ℚ),(160147/100000000:ℚ),(160147/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0920_0_valid : cap_relativeHlawka330Band3Box0920_0.Valid (559/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0920_0) (p:=(559/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(6995670697/10000000000000:ℚ)⟩,⟨(6995670697/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6995670697/10000000000000:ℚ),(6995670697/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0920_1 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2000000000289/2000000000000:ℚ),(711/2500000:ℚ),(160147/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0920_1_valid : cap_relativeHlawka330Band3Box0920_1.Valid (559/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0920_1) (p:=(559/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(6995670697/10000000000000:ℚ)⟩,⟨(3881377/62500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3881377/62500000000:ℚ),(6995670697/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0920_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9998353654347/10000000000000:ℚ),(58371/20000000:ℚ),(8007/5000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0920_2_valid : cap_relativeHlawka330Band3Box0920_2.Valid (559/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0920_2) (p:=(559/160:ℚ)) (caps:=![⟨(3881377/62500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3881377/62500000000:ℚ),(6995670697/10000000000000:ℚ)⟩,⟨(6995670697/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6995670697/10000000000000:ℚ),(6995670697/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0920_3 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(39056068971/39062500000:ℚ),(58371/20000000:ℚ),(14219/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0920_3_valid : cap_relativeHlawka330Band3Box0920_3.Valid (559/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0920_3) (p:=(559/160:ℚ)) (caps:=![⟨(3881377/62500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3881377/62500000000:ℚ),(3881377/62500000000:ℚ)⟩,⟨(6995670697/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6995670697/10000000000000:ℚ),(3881377/62500000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0920_4 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4998353731413/5000000000000:ℚ),(145921/50000000:ℚ),(145921/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0920_4_valid : cap_relativeHlawka330Band3Box0920_4.Valid (559/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0920_4) (p:=(559/160:ℚ)) (caps:=![⟨(3881377/62500000000:ℚ),(3881377/62500000000:ℚ)⟩,⟨(3881377/62500000000:ℚ),(6995670697/10000000000000:ℚ)⟩,⟨(6995670697/10000000000000:ℚ),(3881377/62500000000:ℚ)⟩,⟨(6995670697/10000000000000:ℚ),(6995670697/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0920_5 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2495377723617/2500000000000:ℚ),(160067/100000000:ℚ),(409819/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0920_5_valid : cap_relativeHlawka330Band3Box0920_5.Valid (559/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0920_5) (p:=(559/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(6995670697/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(19701210621/2500000000000:ℚ)⟩,⟨(6995670697/10000000000000:ℚ),(6995670697/10000000000000:ℚ)⟩,⟨(6995670697/10000000000000:ℚ),(19701210621/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0920_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2495377723617/2500000000000:ℚ),(409819/25000000:ℚ),(160067/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0920_6_valid : cap_relativeHlawka330Band3Box0920_6.Valid (559/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0920_6) (p:=(559/160:ℚ)) (caps:=![⟨(6995670697/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6995670697/10000000000000:ℚ),(6995670697/10000000000000:ℚ)⟩,⟨(19701210621/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19701210621/2500000000000:ℚ),(6995670697/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0920_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2000000000289/2000000000000:ℚ),(7029/781250:ℚ),(160147/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0920_7_valid : cap_relativeHlawka330Band3Box0920_7.Valid (559/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0920_7) (p:=(559/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(6995670697/10000000000000:ℚ)⟩,⟨(19701210621/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19701210621/2500000000000:ℚ),(6995670697/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0920_8 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2000000000289/2000000000000:ℚ),(160147/100000000:ℚ),(7029/781250:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0920_8_valid : cap_relativeHlawka330Band3Box0920_8.Valid (559/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0920_8) (p:=(559/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(19701210621/2500000000000:ℚ)⟩,⟨(6995670697/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6995670697/10000000000000:ℚ),(19701210621/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0920_9 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2495377723617/2500000000000:ℚ),(409819/25000000:ℚ),(179853/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0920_9_valid : cap_relativeHlawka330Band3Box0920_9.Valid (559/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0920_9) (p:=(559/160:ℚ)) (caps:=![⟨(6995670697/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6995670697/10000000000000:ℚ),(19701210621/2500000000000:ℚ)⟩,⟨(19701210621/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19701210621/2500000000000:ℚ),(19701210621/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0920_10 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2495377723617/2500000000000:ℚ),(179853/20000000:ℚ),(409819/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0920_10_valid : cap_relativeHlawka330Band3Box0920_10.Valid (559/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0920_10) (p:=(559/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(6995670697/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(19701210621/2500000000000:ℚ)⟩,⟨(19701210621/2500000000000:ℚ),(6995670697/10000000000000:ℚ)⟩,⟨(19701210621/2500000000000:ℚ),(19701210621/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0920_11 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7029/781250:ℚ),(7029/781250:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0920_11_valid : cap_relativeHlawka330Band3Box0920_11.Valid (559/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0920_11) (p:=(559/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(19701210621/2500000000000:ℚ)⟩,⟨(19701210621/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19701210621/2500000000000:ℚ),(19701210621/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0920 : ChartReplay 64 84 12 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative1119d320n64 (by decide) (1119/799:ℚ) 245092365470412218159479673662480523458620852153656226441331534028795530945124672389155276432688369573896543493126316123995638282447710841085737544309320047555147758457366025883584014487257400703965578693815631434303847798030954088075814571477275610627348829589557059536407903273482735838799489211448030491160548608978276412963640237265856805053615749482536210104816005168791045677061316982969013867782355553657890572524953738924909245330336306056292715574838501731342735162700907337449081298821626247646918918389699843625369012501081871508214923970372796738216360866755918194524822526733375295215846122838209971531088877993810524734934197672443078328706043866891167934305664006421475587198275025291818064442734283834726717334065911184795383490637980639783141400100544530775640724073852741973439420515858644848298327929652538161751704386453140034306138428776720777994904984183162994216532919421012654208861508971662492145916088888945323653437918485632554629748443404347152907771979938527694809680488408166465976586328403985889912394190431398814208189450704378316684693876863302615938030522694415808716522372628650101972017321599651080620248059025624076398318947213914168999914875704651570455504522215766344746407090768762818758010032041000517223354514378888156338860810217754159589679134199181439618499546936818365723683874432764481028732847580512199202182290153286617416025666159524851805430559813151814467234341013343055516233965455279602506952534290932575380411255043537498854528679934865478846857428608746404033618128936542379801417351819376013790792710236759297744572977421226654718304875381195738554996892119984860586293104612902380274400235904795984529778292819333510056094145715287707490531773041751746438890003355138648252458963432790251681662263474437294545869141864224740973094396283000304485198625900996826850097255834923199656943780137986323754050167005192866663098518335244279898562920332290580379157176323118944097273343317193197153609542132715126366317477893332765717429343359253550377810501136658476581332727372886575713885450039929769726515113757861967803761833147961036401711396765646379212877217005248884376714738197130308906505873201806991291491669252568 j.val
  caps := ![cap_relativeHlawka330Band3Box0920_0,cap_relativeHlawka330Band3Box0920_1,cap_relativeHlawka330Band3Box0920_2,cap_relativeHlawka330Band3Box0920_3,cap_relativeHlawka330Band3Box0920_4,cap_relativeHlawka330Band3Box0920_5,cap_relativeHlawka330Band3Box0920_6,cap_relativeHlawka330Band3Box0920_7,cap_relativeHlawka330Band3Box0920_8,cap_relativeHlawka330Band3Box0920_9,cap_relativeHlawka330Band3Box0920_10,cap_relativeHlawka330Band3Box0920_11]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (7/60:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0920_0 : ReplayLeaf 84 12 := (decodeReplayLeaf 16 4010331861356282448408123002473197938237047199426559152583424108372683813273223170226481649475833081219986841673052849868841745858115393464702507012017514992586036577716338765166599787731557658398965310969748834286070871256936991829699558851141888 (-69053580268051479104193/14950000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0920_1 : ReplayLeaf 84 12 := (decodeReplayLeaf 16 4010882780001868346093612939448411869495651833204494430537590301961260381311996352722466332195097042122820141193710690359615992264352833875587264810414845198482371384395936052730864522799320113391320247650455604834827230697094878883815968632348801 (-3453153376880471757/747500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0920_2 : ReplayLeaf 84 12 := (decodeReplayLeaf 16 4010870433756394403223187294784218030392652172803948815523394406195469928039947972034266106004257744062200974552686823084286537984638586944963766940296229574884338855922286570357105417989619014902378513416408708369819526326992570124165525790187778 (-10791071076103303603197/2335937500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0920_3 : ReplayLeaf 84 12 := (decodeReplayLeaf 16 4010744809406356949402492245352119476204768608530510923177498265346693504435790374850041966652595278932596758195578918078201473090263633624144178916390080748759592222483707062289633088619490628249741879363213924285719483003031789490384780946116739 (-345303456772676250581339/74750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0920_4 : ReplayLeaf 84 12 := (decodeReplayLeaf 16 4011787936914199973421768359325358978059378479078810928266420376132120875215532288908748131952343845305727158012745344434883207289241375977760740414809094754813729086162220579209030653290244793634824536896744962115971827357263908342834021806039300 (-345393261089868466444901/74750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0920_5 : ReplayLeaf 84 12 := (decodeReplayLeaf 16 4007318101161140865207289501948603507363306765205426991031881687307110904476754476634513190814385290794446360082470746595177343584930827035843539723526326586113374177008816269270527734269784161087478139287804528432136568047292152560677290801553664 (-86252109217912433018079/18687500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0920_6 : ReplayLeaf 84 12 := (decodeReplayLeaf 16 4010889786626409327090366838499085492100525466306380099626560665794819069340819429997600070345360295098580574992661407882573774784493111721314561185048439146384632337805196689972015778023935827445389068820282524477925812874485525060164079209603328 (-345315936802680352768281/74750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0920_7 : ReplayLeaf 84 12 := (decodeReplayLeaf 16 4006476264338989432026302691763070008085757107532596034047508976120443351642190251094827671520940464379514403710979375470508903341343551894460629169783337137704663021208749375300135569816202545338771893158020181659756585611961733626953769569411328 (-86233988918926542293079/18687500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0920_8 : ReplayLeaf 84 12 := (decodeReplayLeaf 16 4011744907383563228350170071609951158264376084729497875494432345571786562364044595496158613704113292195707562406214721350305705378087370953661901323259141537290075545488884898508000620933033428949858349172410052978248192855969131272667262815244418 (-86347389705083303643079/18687500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0920_9 : ReplayLeaf 84 12 := (decodeReplayLeaf 16 4011710916138113857365840927667414009339756617723817436219742687802030378849727375946541950422797792749477092015116546623690580847820272262904431497204822421334744747819873349220919383355199901663801006184111531897909362289668631261409390114824456 (-69077326411393167794193/14950000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0920_10 : ReplayLeaf 84 12 := (decodeReplayLeaf 16 4010976575001762058902436541066015825622936358651269570051998804048541682109263085296498143597219061507755451230175446865704095338628737083374988859534075481937528836761792982567546629528600580691375873011348817082122424783261220876922933835653384 (-345323410614469414893281/74750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0920_11 : ReplayLeaf 84 12 := (decodeReplayLeaf 16 4011665438195927826112176918680605451821421086138486661484542923061963370750238259896925620016735338828839032923273576674730663737985176941731828483913351572076791613425035622715251744786236072189603753176844400433321455760585973226247252089393280 (-69076543597917696185807/14950000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0920_12 : ReplayLeaf 84 12 := (decodeReplayLeaf 16 4008781157296667507535530110232305685492977251749107263577366386009915671903164656200488882437487958534027575114280545853137195719660328782853941545836140590035423973556488069958881868882108230894132903160041603626233271381062173738914379659759744 (-345134394151438747365597/74750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0920_13 : ReplayLeaf 84 12 := (decodeReplayLeaf 16 4011615402040749602989173069320622635612951588948558634903549204556869598715170852922378309970357769243959550457305099817824509750695128418097929000945354196736862075743284699292449224493256117752631851464713990643940100193683169440157528736596096 (-13815136529739416907/2990000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0920_14 : ReplayLeaf 84 12 := (decodeReplayLeaf 16 4011824194242678867263492581087328799473935639013859721429132051036175875945721107357020312801169770025084507615682397086168179465854245320705360930343383437624174230745802162074714582199997512942985583140369853527906847445646881597030903469199488 (-345396380773393932293281/74750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0920_15 : ReplayLeaf 84 12 := (decodeReplayLeaf 16 4008794910076435871801676713262988361175166053102495149265868879858957951442053128456092466816890109756332099388490052560371979174253672242724407808432647611266035873144962044574566513542420254761060766738265431925480902800502706521217517134577792 (-345135584656288590601537/74750000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0920 : ChartTree 84 12 :=
  .split 0 false
    (.split 1 true
      (.split 2 false
        (.split 0 true
          (.split 1 false
            (.split 2 true
              (.split 1 false
                (.leaf leaf_relativeHlawka330Band3Box0920_0)
                (.split 0 false
                  (.leaf leaf_relativeHlawka330Band3Box0920_1)
                  (.split 2 false
                    (.leaf leaf_relativeHlawka330Band3Box0920_2)
                    (.split 0 true
                      (.leaf leaf_relativeHlawka330Band3Box0920_3)
                      (.leaf leaf_relativeHlawka330Band3Box0920_4)))))
              (.leaf leaf_relativeHlawka330Band3Box0920_5))
            (.split 2 true
              (.leaf leaf_relativeHlawka330Band3Box0920_6)
              (.leaf leaf_relativeHlawka330Band3Box0920_7)))
          (.leaf leaf_relativeHlawka330Band3Box0920_8))
        (.leaf leaf_relativeHlawka330Band3Box0920_9))
      (.leaf leaf_relativeHlawka330Band3Box0920_10))
    (.split 1 true
      (.split 2 false
        (.split 1 false
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band3Box0920_11)
            (.leaf leaf_relativeHlawka330Band3Box0920_12))
          (.leaf leaf_relativeHlawka330Band3Box0920_13))
        (.leaf leaf_relativeHlawka330Band3Box0920_14))
      (.leaf leaf_relativeHlawka330Band3Box0920_15))

private def supportIndex_relativeHlawka330Band3Box0920 {n : ℕ} (start : ℕ) (h : start+n≤84)
    (j : Fin n) : Fin 84 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0920_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0920.support (supportIndex_relativeHlawka330Band3Box0920 0 (by decide) j)).witness).Valid supportGridRelative1119d320n64 (1119/799:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0920_through84 : ∀ j : Fin 20, ((model_relativeHlawka330Band3Box0920.support (supportIndex_relativeHlawka330Band3Box0920 64 (by decide) j)).witness).Valid supportGridRelative1119d320n64 (1119/799:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0920 : ∀ j, ((model_relativeHlawka330Band3Box0920.support j).witness).Valid supportGridRelative1119d320n64 (1119/799:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0920 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0920_through64 a
    rwa [hEq] at hValid
  by_cases ht84 : j.val<84
  · let a : Fin 20 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0920 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0920_through84 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0920_0_valid : leaf_relativeHlawka330Band3Box0920_0.Valid model_relativeHlawka330Band3Box0920 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0920) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band3Box0920_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0920_1_valid : leaf_relativeHlawka330Band3Box0920_1.Valid model_relativeHlawka330Band3Box0920 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0920) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band3Box0920_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0920_2_valid : leaf_relativeHlawka330Band3Box0920_2.Valid model_relativeHlawka330Band3Box0920 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0920) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false) leaf_relativeHlawka330Band3Box0920_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0920_3_valid : leaf_relativeHlawka330Band3Box0920_3.Valid model_relativeHlawka330Band3Box0920 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0920) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka330Band3Box0920_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0920_4_valid : leaf_relativeHlawka330Band3Box0920_4.Valid model_relativeHlawka330Band3Box0920 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0920) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka330Band3Box0920_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0920_5_valid : leaf_relativeHlawka330Band3Box0920_5.Valid model_relativeHlawka330Band3Box0920 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0920) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka330Band3Box0920_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0920_6_valid : leaf_relativeHlawka330Band3Box0920_6.Valid model_relativeHlawka330Band3Box0920 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0920) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true false) leaf_relativeHlawka330Band3Box0920_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0920_7_valid : leaf_relativeHlawka330Band3Box0920_7.Valid model_relativeHlawka330Band3Box0920 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0920) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true true) leaf_relativeHlawka330Band3Box0920_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0920_8_valid : leaf_relativeHlawka330Band3Box0920_8.Valid model_relativeHlawka330Band3Box0920 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0920) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band3Box0920_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0920_9_valid : leaf_relativeHlawka330Band3Box0920_9.Valid model_relativeHlawka330Band3Box0920 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0920) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band3Box0920_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0920_10_valid : leaf_relativeHlawka330Band3Box0920_10.Valid model_relativeHlawka330Band3Box0920 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0920) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka330Band3Box0920_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0920_11_valid : leaf_relativeHlawka330Band3Box0920_11.Valid model_relativeHlawka330Band3Box0920 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0920) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false) leaf_relativeHlawka330Band3Box0920_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0920_12_valid : leaf_relativeHlawka330Band3Box0920_12.Valid model_relativeHlawka330Band3Box0920 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0920) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka330Band3Box0920_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0920_13_valid : leaf_relativeHlawka330Band3Box0920_13.Valid model_relativeHlawka330Band3Box0920 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0920) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band3Box0920_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0920_14_valid : leaf_relativeHlawka330Band3Box0920_14.Valid model_relativeHlawka330Band3Box0920 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0920) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band3Box0920_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0920_15_valid : leaf_relativeHlawka330Band3Box0920_15.Valid model_relativeHlawka330Band3Box0920 (((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0920) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka330Band3Box0920_15 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0920 : tree_relativeHlawka330Band3Box0920.Valid model_relativeHlawka330Band3Box0920 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0920_0_valid,⟨leaf_relativeHlawka330Band3Box0920_1_valid,⟨leaf_relativeHlawka330Band3Box0920_2_valid,⟨leaf_relativeHlawka330Band3Box0920_3_valid,leaf_relativeHlawka330Band3Box0920_4_valid⟩⟩⟩⟩,leaf_relativeHlawka330Band3Box0920_5_valid⟩,⟨leaf_relativeHlawka330Band3Box0920_6_valid,leaf_relativeHlawka330Band3Box0920_7_valid⟩⟩,leaf_relativeHlawka330Band3Box0920_8_valid⟩,leaf_relativeHlawka330Band3Box0920_9_valid⟩,leaf_relativeHlawka330Band3Box0920_10_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0920_11_valid,leaf_relativeHlawka330Band3Box0920_12_valid⟩,leaf_relativeHlawka330Band3Box0920_13_valid⟩,leaf_relativeHlawka330Band3Box0920_14_valid⟩,leaf_relativeHlawka330Band3Box0920_15_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0920 (p : ℝ) (hpa : (559/160 : ℝ)≤p) (hpb : p≤(1119/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (113929547/89700000 : ℝ) (6741657249/3214250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0920.orders model_relativeHlawka330Band3Box0920.signs := by
    simpa only [model_relativeHlawka330Band3Box0920,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0920.orders model_relativeHlawka330Band3Box0920.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0920.orders model_relativeHlawka330Band3Box0920.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0920.caps j).Valid (559/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0920_0_valid
    · exact cap_relativeHlawka330Band3Box0920_1_valid
    · exact cap_relativeHlawka330Band3Box0920_2_valid
    · exact cap_relativeHlawka330Band3Box0920_3_valid
    · exact cap_relativeHlawka330Band3Box0920_4_valid
    · exact cap_relativeHlawka330Band3Box0920_5_valid
    · exact cap_relativeHlawka330Band3Box0920_6_valid
    · exact cap_relativeHlawka330Band3Box0920_7_valid
    · exact cap_relativeHlawka330Band3Box0920_8_valid
    · exact cap_relativeHlawka330Band3Box0920_9_valid
    · exact cap_relativeHlawka330Band3Box0920_10_valid
    · exact cap_relativeHlawka330Band3Box0920_11_valid
  have hExtra : model_relativeHlawka330Band3Box0920.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0920.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0920,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0920.signs i (model_relativeHlawka330Band3Box0920.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0920 p (559/160 : ℝ) (1119/320:ℚ) (1119/799:ℚ) supportGridRelative1119d320n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative1119d320n64,support_relativeHlawka330Band3Box0920,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0920 valid_relativeHlawka330Band3Box0920
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (559/160 : ℝ)≤p) (hb : p≤(1119/320 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (113929547/89700000 : ℝ) (6741657249/3214250000 : ℝ) (727283/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band3Box0920 p ha hb X h he ht

#print axioms solution
