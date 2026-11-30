-- Prove2me | solution 1 for Hlawka330.b1r27
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:19:20.419145+00:00
-- url     : https://prove2.me/submissions/283ff894-8026-41a2-855b-58a6748273a1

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

def gridExponentsRelative539d160n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10222943761163, 10222943761166), (10447340260662, 10447340260665), (10673176737878, 10673176737881),
  (10900440733690, 10900440733693), (11129120079006, 11129120079009), (11359202883891, 11359202883894), (11590677527253, 11590677527256),
  (11823532647057, 11823532647060), (12057757131016, 12057757131019), (12293340107747, 12293340107750), (12530270938352, 12530270938355),
  (12768539208406, 12768539208409), (13008134720322, 13008134720325), (13249047486065, 13249047486068), (13491267720213, 13491267720216),
  (13734785833324, 13734785833327), (13979592425605, 13979592425608), (14225678280857, 14225678280860), (14473034360691, 14473034360694),
  (14721651798991, 14721651798994), (14971521896611, 14971521896614), (15222636116298, 15222636116301), (15474986077830, 15474986077833),
  (15728563553349, 15728563553352), (15983360462885, 15983360462888), (16239368870067, 16239368870070), (16496580977995, 16496580977998),
  (16754989125281, 16754989125284), (17014585782244, 17014585782247), (17275363547249, 17275363547252), (17537315143189, 17537315143192),
  (17800433414098, 17800433414101), (18064711321887, 18064711321890), (18330141943210, 18330141943213), (18596718466436, 18596718466439),
  (18864434188732, 18864434188735), (19133282513255, 19133282513258), (19403256946440, 19403256946443), (19674351095386, 19674351095389),
  (19946558665325, 19946558665328), (20219873457195, 20219873457198), (20494289365274, 20494289365277), (20769800374914, 20769800374917),
  (21046400560338, 21046400560341), (21324084082517, 21324084082520), (21602845187110, 21602845187113), (21882678202483, 21882678202486),
  (22163577537775, 22163577537778), (22445537681044, 22445537681047), (22728553197456, 22728553197459), (23012618727545, 23012618727548),
  (23297728985512, 23297728985515), (23583878757595, 23583878757598), (23871062900469, 23871062900472), (24159276339711, 24159276339714),
  (24448514068301, 24448514068304), (24738771145176, 24738771145179), (25030042693815, 25030042693818), (25322323900880, 25322323900883),
  (25615610014885, 25615610014888), (25909896344911, 25909896344914), (26205178259351, 26205178259354), (26501451184698, 26501451184701),
  (26798710604362, 26798710604365)
]

def supportGridRelative539d160n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative539d160n64[i.val]!⟩

theorem supportGridValidRelative539d160n64 : supportGridRelative539d160n64.Valid (539/379:ℚ) (539/379:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (269/80 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2289257643269/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (314988357791/2000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12289257643269/10000000000000 : ℝ) ^ (269/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12289257643269/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(269/80:ℚ)) ⟨12289257643269, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (433256232257/312500000000 : ℝ) ^ (269/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(433256232257/312500000000:ℚ)) (y:=(3:ℚ)) (p:=(269/80:ℚ)) ⟨433256232257, 312500000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (269/80 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(137637007/112643750:ℚ),(4906074279/2252875000:ℚ),(720403/1000000:ℚ),(2289257643269/10000000000000:ℚ),(314988357791/2000000000000:ℚ)⟩
private def cap_relativeHlawka330Band1Box0270_0 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1063/2500000:ℚ),(218599/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0270_0_valid : cap_relativeHlawka330Band1Box0270_0.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0270_0) (p:=(269/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(893606993/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(893606993/10000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0270_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(218599/100000000:ℚ),(218599/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0270_1_valid : cap_relativeHlawka330Band1Box0270_1.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0270_1) (p:=(269/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0270_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1999559802177/2000000000000:ℚ),(197339/50000000:ℚ),(43717/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0270_2_valid : cap_relativeHlawka330Band1Box0270_2.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0270_2) (p:=(269/80:ℚ)) (caps:=![⟨(893606993/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(893606993/10000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0270_3 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(1249724876417/1250000000000:ℚ),(197339/50000000:ℚ),(42517/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0270_3_valid : cap_relativeHlawka330Band1Box0270_3.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0270_3) (p:=(269/80:ℚ)) (caps:=![⟨(893606993/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(893606993/10000000000000:ℚ),(893606993/10000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(893606993/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0270_4 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4997799158793/5000000000000:ℚ),(394653/100000000:ℚ),(394653/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0270_4_valid : cap_relativeHlawka330Band1Box0270_4.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0270_4) (p:=(269/80:ℚ)) (caps:=![⟨(893606993/10000000000000:ℚ),(893606993/10000000000000:ℚ)⟩,⟨(893606993/10000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(893606993/10000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0270_5 : RectangleCap := ⟨⟨(1/16:ℚ),(3/32:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4998259434573/5000000000000:ℚ),(49473/20000000:ℚ),(394653/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0270_5_valid : cap_relativeHlawka330Band1Box0270_5.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0270_5) (p:=(269/80:ℚ)) (caps:=![⟨(893606993/10000000000000:ℚ),(893606993/10000000000000:ℚ)⟩,⟨(893606993/10000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(436680129/1250000000000:ℚ),(893606993/10000000000000:ℚ)⟩,⟨(436680129/1250000000000:ℚ),(4595469871/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0270_6 : RectangleCap := ⟨⟨(3/32:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9993757678561/10000000000000:ℚ),(27097/5000000:ℚ),(394581/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0270_6_valid : cap_relativeHlawka330Band1Box0270_6.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0270_6) (p:=(269/80:ℚ)) (caps:=![⟨(436680129/1250000000000:ℚ),(893606993/10000000000000:ℚ)⟩,⟨(436680129/1250000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(893606993/10000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0270_7 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(4998259434573/5000000000000:ℚ),(394653/100000000:ℚ),(49473/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0270_7_valid : cap_relativeHlawka330Band1Box0270_7.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0270_7) (p:=(269/80:ℚ)) (caps:=![⟨(893606993/10000000000000:ℚ),(893606993/10000000000000:ℚ)⟩,⟨(893606993/10000000000000:ℚ),(436680129/1250000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(893606993/10000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(436680129/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0270_8 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(3/32:ℚ),(1/8:ℚ)⟩,⟨(9993757678561/10000000000000:ℚ),(394581/100000000:ℚ),(27097/5000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0270_8_valid : cap_relativeHlawka330Band1Box0270_8.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0270_8) (p:=(269/80:ℚ)) (caps:=![⟨(893606993/10000000000000:ℚ),(436680129/1250000000000:ℚ)⟩,⟨(893606993/10000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(436680129/1250000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0270_9 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1995488916579/2000000000000:ℚ),(109229/50000000:ℚ),(252879/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0270_9_valid : cap_relativeHlawka330Band1Box0270_9.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0270_9) (p:=(269/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0270_10 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1995488916579/2000000000000:ℚ),(252879/12500000:ℚ),(109229/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0270_10_valid : cap_relativeHlawka330Band1Box0270_10.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0270_10) (p:=(269/80:ℚ)) (caps:=![⟨(4595469871/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0270_11 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(625000000477/625000000000:ℚ),(218599/100000000:ℚ),(224163/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0270_11_valid : cap_relativeHlawka330Band1Box0270_11.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0270_11) (p:=(269/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0270_12 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(625000000477/625000000000:ℚ),(224163/20000000:ℚ),(218599/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0270_12_valid : cap_relativeHlawka330Band1Box0270_12.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0270_12) (p:=(269/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0270_13 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9977444595063/10000000000000:ℚ),(252879/12500000:ℚ),(224019/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0270_13_valid : cap_relativeHlawka330Band1Box0270_13.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0270_13) (p:=(269/80:ℚ)) (caps:=![⟨(4595469871/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0270_14 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9977444595063/10000000000000:ℚ),(224019/20000000:ℚ),(252879/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0270_14_valid : cap_relativeHlawka330Band1Box0270_14.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0270_14) (p:=(269/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0270_15 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(625000000477/625000000000:ℚ),(224163/20000000:ℚ),(224163/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0270_15_valid : cap_relativeHlawka330Band1Box0270_15.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0270_15) (p:=(269/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0270 : ChartReplay 64 113 16 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative539d160n64 (by decide) (539/379:ℚ) 701890326159609499813828332201817003378707211623873500790080212528885733552792688012760886765096967198618739162488686036711116151085347105505243459839250594267464248494420702277239161669857931595744500372001477588846758460845985780378680706809530458426418867632086607146711530001760575339256864602684979423389834280066065472581889297763324967919250067335150808951130326248694378368930997479339455538697540112108909151559091497000179079081997713700373965546639124313796753469916802246233516405913589780827325191743040883371820738450540750823200125338933776371789873619045172349330974375383923058142048352035720248390950451136973954689261891577087499109650357825442028002660597707306711139611717297434025208190044038283400771287211792616418793374531112339665373435124805504187663218742993051562802304015166915910014616911881663552799814559337818977267322361138448723837454001761769871338436638334367897448978244261207493575772539202623596659074079611860614635967737433947718662147342559938569305177849415186045530143389472636366495433536774398950056590317619233296172327272431963223579912504797324780710595116529841140596046552686856149337592974233224712170949571957200242785459831812554924141299603255799967092449082579716929956116780766662191341253326850506648797685567044718868675028357043532675578276577653052040824858882270183840698928370638143232927187058297571999112457917721461132641468635523417649658868032906281605647979220770835068824942632700137913149902401799287167683715540590514443420411358294183120376531468511919857880289959411958957795985661054145301639545785625936112745953364849301058536727226260035624951933914002317561047937175641405339497102409304927063888641616116974915461575262068007650357275349411452041822441123688892849727071164879135196728292677215873864062165084584634031857924064419815529016619637753000660561751103419196590269359972038506589411714443265592561050790607728941360499001966477868139993267457682747603732645020812889268038515111971893366130987546083335780164380920014056661284633321955420108927028739229353105303532054437554063590814658799034791117221091525050110760368225361193580641706763036840983226528476521369798030480825631980060591303008869282435480298772616258066109316382860171074074053041115297700238529963696316815000760689260248611629536225228466328739782293111643654434996797512923307965405985479363771520270567978015022628275761029520348202462634959410410185286838155278345431963269581747706836326493818936447599443674743146946372649021989386693594023167725924219984723116069544961094773557045651433830301443196772819367313737417914535947499806058532472197059406430015506869225256515352016005550769369852308499126028485259603267746564372062166703983874659592477607438462376063859587523334450669491426783232009916583084572360076810630430645341040384844855862171561657939370468023339201421976178392948473662800413442312212294138968134113513118929731298446579876758842349 j.val
  caps := ![cap_relativeHlawka330Band1Box0270_0,cap_relativeHlawka330Band1Box0270_1,cap_relativeHlawka330Band1Box0270_2,cap_relativeHlawka330Band1Box0270_3,cap_relativeHlawka330Band1Box0270_4,cap_relativeHlawka330Band1Box0270_5,cap_relativeHlawka330Band1Box0270_6,cap_relativeHlawka330Band1Box0270_7,cap_relativeHlawka330Band1Box0270_8,cap_relativeHlawka330Band1Box0270_9,cap_relativeHlawka330Band1Box0270_10,cap_relativeHlawka330Band1Box0270_11,cap_relativeHlawka330Band1Box0270_12,cap_relativeHlawka330Band1Box0270_13,cap_relativeHlawka330Band1Box0270_14,cap_relativeHlawka330Band1Box0270_15]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0270_0 : ReplayLeaf 113 16 := (decodeReplayLeaf 16 3760523478444313279354851579889627588010962786794410975319076314613393512876394493644156600477568444660621504995484710926413181486672458844146345325271201506488142184608116537065182890597948513685548347193173177428501140517672554316509706681766017 (-39031037886550726701878487/9011500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0270_1 : ReplayLeaf 113 16 := (decodeReplayLeaf 16 3760514935050821318150225192077645826747601733745115692038159843770121375549956623138981956926548028926840204098707013858634147775656950941019961243684274441350208413861518776547727029202253133252278674912526609482070894497313045927643639454257410 (-39030948498243136078437969/9011500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0270_2 : ReplayLeaf 113 16 := (decodeReplayLeaf 16 3760507954473212330523650974356395523018166125715703620824445113922485722243207454090202299809243920332606830165448565470022427429391278965520089881329871456904711428396399522355715685066717278682773989815008607879642081214407408837272505277632770 (-39030876592119680523540477/9011500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0270_3 : ReplayLeaf 113 16 := (decodeReplayLeaf 16 3760230580700962776832311585635848926123565015914070025095429622200620519533029087291708103584733229270451293287011499081118731341720525055897568156534398136996596851790807587966405319648296057460402032115177505592068204573346974920537774462922883 (-39027997288882862553140373/9011500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0270_4 : ReplayLeaf 113 16 := (decodeReplayLeaf 16 3760347401188195788880186842706872159114981376781043283098120383724717592663870827039077003113635014991461708261176047989395943690576772929738750562040604518883997130118986006143583286973663342677044134291810287114399867813388542074424597521256708 (-39029209853493357279132009/9011500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0270_5 : ReplayLeaf 113 16 := (decodeReplayLeaf 16 3760523191928068681935795359232715410998294788297100024163287634382618467927952410934381741257456008064302180589107505572548461324207228082349255637197662248216637683810142773644324123862330210387186037516521856158675159358842524202988493861179653 (-9757758528807775481368551/2252875000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0270_6 : ReplayLeaf 113 16 := (decodeReplayLeaf 16 3759618686189020653736875848036352666973843557130792929436254658684837640205677046028364993159940435085903138710717326363683108776929418721397279181035793833995321699014161389472830893851391354106591664365500071191876299201971033936320570780438789 (-39021646595867836465779309/9011500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0270_7 : ReplayLeaf 113 16 := (decodeReplayLeaf 16 3760375193263975910286832626385983834498076758721806763493974415914486930662736393653757244549115212198844927980527064747546357204020170265775081713011601005520186854389816646540983517149326217228154650087227546842634244307889265940157467113824384 (-4878687259022018842484829/1126437500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0270_8 : ReplayLeaf 113 16 := (decodeReplayLeaf 16 3760534965141051400157419839582962343785906630344260493405288979915058272010331502928673276984188533238324215348275739166717623016553230483586588283909756434794749030763966639839195714823214810002491720103816642654000140004998909095578861658591495 (-9757789087187113353446121/2252875000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0270_9 : ReplayLeaf 113 16 := (decodeReplayLeaf 16 3760360502794678461679963076299759578437900591933320412984375344358412233478171198187240830002296865931506879328862895724297092794045447122713228849777944979025857948088917903913753587840355666272714638901561181706738576840539402431815427369193602 (-39029345636375714311889589/9011500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0270_10 : ReplayLeaf 113 16 := (decodeReplayLeaf 16 3754804379768481702200707649699159990113108102403133748893342863941758594302454982823098915177160478263867096353293809461503450508805965116074647175590050918874176435357829154342505224117900429427946358825903753657146459271218916554112689278177537 (-2435729845992453036666147/563218750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0270_11 : ReplayLeaf 113 16 := (decodeReplayLeaf 16 3759611835846068768838358421518658969499564524022341720538987210346547033652993194793716945875839641890459714304368560241158221372524352368200810922390188642420892782714697892967044438537697610004607872599154092850777720333907106734754891380969729 (-39021575221968275245577109/9011500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0270_12 : ReplayLeaf 113 16 := (decodeReplayLeaf 16 3754133436863104216433770944204681007986862835500684068201114100257527619722685046887187344086050422258867405063202039196252891468808644125836972725540731807319694366630588100681095336916802346633326998315036622796583602670530611024055598276038913 (-779294277119808024963/180230000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0270_13 : ReplayLeaf 113 16 := (decodeReplayLeaf 16 3760007645015295239994693034017115049989337804836458619262899255049685075026994492801138366381766390772464277545773616918523692299363218190774797543869299757523344236063824810063386481592943562313856798616027576580628888703135012225161985273368704 (-2439105218206192410947397/563218750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0270_14 : ReplayLeaf 113 16 := (decodeReplayLeaf 16 3757915842003224048948678389123096582308489910930427205036668755003864528413747073313909796092292266108098920519538742008199602166367027374162290073224105616061577080758327028971313852328054779061339508451014081837894363331972296673689025879507072 (-7800794480569121171484027/1802300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0270_15 : ReplayLeaf 113 16 := (decodeReplayLeaf 16 3759774733354908993274732061637644530349791761809468272433313795717885565442529479457888369763137715395652016784260460629253880455613521390140437335583431306257516826951195294337528101628691273800534221704433743161021953190114347553558239052714252 (-7804653158612660462954493/1802300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0270_16 : ReplayLeaf 113 16 := (decodeReplayLeaf 16 3760146423065679527084729908487860273450959555351490715415339535089216136798922802393306203893714201968950610773932815773080614237465768077614441382671089259301591954641801505560729484164369438502249890747449334308752128204392137461765834483032194 (-4878390553287036057456369/1126437500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0270_17 : ReplayLeaf 113 16 := (decodeReplayLeaf 16 3759151794944062177542574229360790733289892282383825321757512345882309675357495324859276807977484415411476426478178377754415811590971625388081634431027102968181736166244860310887633074314944695322592656590674424387559278373436573593481661722767490 (-3901680170199959906665233/901150000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0270_18 : ReplayLeaf 113 16 := (decodeReplayLeaf 16 3758661643789383348383815219025353692191020611028085766586916425590326969031817601604435061905394854312652581399203182215042182634243967198236160150212217644339487867890237685149794456866100936702691954467515081758061232291931107443814629771980930 (-39011713437412844799909681/9011500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0270_19 : ReplayLeaf 113 16 := (decodeReplayLeaf 16 3757685482942113426808713351905670320456850411476494712502352598869088358412680445841988421537260787754657135560699136746960741404821232662610284896546397797461969676787705903659291036892502898421644932765910957174865224172047174077496824200319247 (-156006325223102629287/36046000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0270 : ChartTree 113 16 :=
  .split 1 true
    (.split 0 true
      (.split 2 false
        (.split 0 false
          (.split 1 false
            (.split 2 true
              (.split 0 false
                (.leaf leaf_relativeHlawka330Band1Box0270_0)
                (.split 1 false
                  (.leaf leaf_relativeHlawka330Band1Box0270_1)
                  (.split 2 false
                    (.leaf leaf_relativeHlawka330Band1Box0270_2)
                    (.split 0 true
                      (.leaf leaf_relativeHlawka330Band1Box0270_3)
                      (.split 2 true
                        (.leaf leaf_relativeHlawka330Band1Box0270_4)
                        (.split 1 true
                          (.split 0 false
                            (.split 2 false
                              (.leaf leaf_relativeHlawka330Band1Box0270_5)
                              (.leaf leaf_relativeHlawka330Band1Box0270_6))
                            (.leaf leaf_relativeHlawka330Band1Box0270_7))
                          (.split 0 true
                            (.leaf leaf_relativeHlawka330Band1Box0270_8)
                            (.leaf leaf_relativeHlawka330Band1Box0270_9))))))))
              (.leaf leaf_relativeHlawka330Band1Box0270_10))
            (.split 2 true
              (.leaf leaf_relativeHlawka330Band1Box0270_11)
              (.leaf leaf_relativeHlawka330Band1Box0270_12)))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band1Box0270_13)
            (.leaf leaf_relativeHlawka330Band1Box0270_14)))
        (.leaf leaf_relativeHlawka330Band1Box0270_15))
      (.split 2 false
        (.split 1 false
          (.leaf leaf_relativeHlawka330Band1Box0270_16)
          (.leaf leaf_relativeHlawka330Band1Box0270_17))
        (.leaf leaf_relativeHlawka330Band1Box0270_18)))
    (.leaf leaf_relativeHlawka330Band1Box0270_19)

private def supportIndex_relativeHlawka330Band1Box0270 {n : ℕ} (start : ℕ) (h : start+n≤113)
    (j : Fin n) : Fin 113 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0270_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0270.support (supportIndex_relativeHlawka330Band1Box0270 0 (by decide) j)).witness).Valid supportGridRelative539d160n64 (539/379:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0270_through113 : ∀ j : Fin 49, ((model_relativeHlawka330Band1Box0270.support (supportIndex_relativeHlawka330Band1Box0270 64 (by decide) j)).witness).Valid supportGridRelative539d160n64 (539/379:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0270 : ∀ j, ((model_relativeHlawka330Band1Box0270.support j).witness).Valid supportGridRelative539d160n64 (539/379:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0270 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0270_through64 a
    rwa [hEq] at hValid
  by_cases ht113 : j.val<113
  · let a : Fin 49 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0270 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0270_through113 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0270_0_valid : leaf_relativeHlawka330Band1Box0270_0.Valid model_relativeHlawka330Band1Box0270 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0270) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 false false) leaf_relativeHlawka330Band1Box0270_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0270_1_valid : leaf_relativeHlawka330Band1Box0270_1.Valid model_relativeHlawka330Band1Box0270 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0270) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 false false) leaf_relativeHlawka330Band1Box0270_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0270_2_valid : leaf_relativeHlawka330Band1Box0270_2.Valid model_relativeHlawka330Band1Box0270 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0270) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band1Box0270_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0270_3_valid : leaf_relativeHlawka330Band1Box0270_3.Valid model_relativeHlawka330Band1Box0270 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0270) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka330Band1Box0270_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0270_4_valid : leaf_relativeHlawka330Band1Box0270_4.Valid model_relativeHlawka330Band1Box0270 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0270) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false) leaf_relativeHlawka330Band1Box0270_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0270_5_valid : leaf_relativeHlawka330Band1Box0270_5.Valid model_relativeHlawka330Band1Box0270 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0270) (R:=((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka330Band1Box0270_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0270_6_valid : leaf_relativeHlawka330Band1Box0270_6.Valid model_relativeHlawka330Band1Box0270 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0270) (R:=((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0270_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0270_7_valid : leaf_relativeHlawka330Band1Box0270_7.Valid model_relativeHlawka330Band1Box0270 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0270) (R:=(((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka330Band1Box0270_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0270_8_valid : leaf_relativeHlawka330Band1Box0270_8.Valid model_relativeHlawka330Band1Box0270 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0270) (R:=(((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 true true).bisect 0 true false) leaf_relativeHlawka330Band1Box0270_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0270_9_valid : leaf_relativeHlawka330Band1Box0270_9.Valid model_relativeHlawka330Band1Box0270 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0270) (R:=(((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka330Band1Box0270_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0270_10_valid : leaf_relativeHlawka330Band1Box0270_10.Valid model_relativeHlawka330Band1Box0270 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0270) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka330Band1Box0270_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0270_11_valid : leaf_relativeHlawka330Band1Box0270_11.Valid model_relativeHlawka330Band1Box0270 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0270) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 2 true false) leaf_relativeHlawka330Band1Box0270_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0270_12_valid : leaf_relativeHlawka330Band1Box0270_12.Valid model_relativeHlawka330Band1Box0270 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0270) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 2 true true) leaf_relativeHlawka330Band1Box0270_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0270_13_valid : leaf_relativeHlawka330Band1Box0270_13.Valid model_relativeHlawka330Band1Box0270 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0270) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 0 false true).bisect 1 false false) leaf_relativeHlawka330Band1Box0270_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0270_14_valid : leaf_relativeHlawka330Band1Box0270_14.Valid model_relativeHlawka330Band1Box0270 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0270) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 0 false true).bisect 1 false true) leaf_relativeHlawka330Band1Box0270_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0270_15_valid : leaf_relativeHlawka330Band1Box0270_15.Valid model_relativeHlawka330Band1Box0270 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0270) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka330Band1Box0270_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0270_16_valid : leaf_relativeHlawka330Band1Box0270_16.Valid model_relativeHlawka330Band1Box0270 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0270) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka330Band1Box0270_16 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0270_17_valid : leaf_relativeHlawka330Band1Box0270_17.Valid model_relativeHlawka330Band1Box0270 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0270) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band1Box0270_17 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0270_18_valid : leaf_relativeHlawka330Band1Box0270_18.Valid model_relativeHlawka330Band1Box0270 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0270) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka330Band1Box0270_18 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0270_19_valid : leaf_relativeHlawka330Band1Box0270_19.Valid model_relativeHlawka330Band1Box0270 ((tailRatioRanges (1/4:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0270) (R:=(tailRatioRanges (1/4:ℚ)).bisect 1 true true) leaf_relativeHlawka330Band1Box0270_19 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0270 : tree_relativeHlawka330Band1Box0270.Valid model_relativeHlawka330Band1Box0270 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0270_0_valid,⟨leaf_relativeHlawka330Band1Box0270_1_valid,⟨leaf_relativeHlawka330Band1Box0270_2_valid,⟨leaf_relativeHlawka330Band1Box0270_3_valid,⟨leaf_relativeHlawka330Band1Box0270_4_valid,⟨⟨⟨leaf_relativeHlawka330Band1Box0270_5_valid,leaf_relativeHlawka330Band1Box0270_6_valid⟩,leaf_relativeHlawka330Band1Box0270_7_valid⟩,⟨leaf_relativeHlawka330Band1Box0270_8_valid,leaf_relativeHlawka330Band1Box0270_9_valid⟩⟩⟩⟩⟩⟩⟩,leaf_relativeHlawka330Band1Box0270_10_valid⟩,⟨leaf_relativeHlawka330Band1Box0270_11_valid,leaf_relativeHlawka330Band1Box0270_12_valid⟩⟩,⟨leaf_relativeHlawka330Band1Box0270_13_valid,leaf_relativeHlawka330Band1Box0270_14_valid⟩⟩,leaf_relativeHlawka330Band1Box0270_15_valid⟩,⟨⟨leaf_relativeHlawka330Band1Box0270_16_valid,leaf_relativeHlawka330Band1Box0270_17_valid⟩,leaf_relativeHlawka330Band1Box0270_18_valid⟩⟩,leaf_relativeHlawka330Band1Box0270_19_valid⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0270 (p : ℝ) (hpa : (269/80 : ℝ)≤p) (hpb : p≤(539/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (137637007/112643750 : ℝ) (4906074279/2252875000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0270.orders model_relativeHlawka330Band1Box0270.signs := by
    simpa only [model_relativeHlawka330Band1Box0270,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0270.orders model_relativeHlawka330Band1Box0270.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0270.orders model_relativeHlawka330Band1Box0270.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0270.caps j).Valid (269/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0270_0_valid
    · exact cap_relativeHlawka330Band1Box0270_1_valid
    · exact cap_relativeHlawka330Band1Box0270_2_valid
    · exact cap_relativeHlawka330Band1Box0270_3_valid
    · exact cap_relativeHlawka330Band1Box0270_4_valid
    · exact cap_relativeHlawka330Band1Box0270_5_valid
    · exact cap_relativeHlawka330Band1Box0270_6_valid
    · exact cap_relativeHlawka330Band1Box0270_7_valid
    · exact cap_relativeHlawka330Band1Box0270_8_valid
    · exact cap_relativeHlawka330Band1Box0270_9_valid
    · exact cap_relativeHlawka330Band1Box0270_10_valid
    · exact cap_relativeHlawka330Band1Box0270_11_valid
    · exact cap_relativeHlawka330Band1Box0270_12_valid
    · exact cap_relativeHlawka330Band1Box0270_13_valid
    · exact cap_relativeHlawka330Band1Box0270_14_valid
    · exact cap_relativeHlawka330Band1Box0270_15_valid
  have hExtra : model_relativeHlawka330Band1Box0270.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0270.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0270,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0270.signs i (model_relativeHlawka330Band1Box0270.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0270 p (269/80 : ℝ) (539/160:ℚ) (539/379:ℚ) supportGridRelative539d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative539d160n64,support_relativeHlawka330Band1Box0270,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0270 valid_relativeHlawka330Band1Box0270
private def cap_relativeHlawka330Band1Box0271_7 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1997370579079/2000000000000:ℚ),(1270367/100000000:ℚ),(109229/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0271_7_valid : cap_relativeHlawka330Band1Box0271_7.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0271_7) (p:=(269/80:ℚ)) (caps:=![⟨(4595469871/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(7186158187/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7186158187/2000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0271_8 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(995862795767/1000000000000:ℚ),(2775697/100000000:ℚ),(218049/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0271_8_valid : cap_relativeHlawka330Band1Box0271_8.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0271_8) (p:=(269/80:ℚ)) (caps:=![⟨(7186158187/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7186158187/2000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0271_9 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9954919882563/10000000000000:ℚ),(2021733/100000000:ℚ),(2021733/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0271_9_valid : cap_relativeHlawka330Band1Box0271_9.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0271_9) (p:=(269/80:ℚ)) (caps:=![⟨(4595469871/5000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0271 : ChartReplay 64 102 11 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative539d160n64 (by decide) (539/379:ℚ) 1180024700347910591314979694668806470479515505551687826611015891820987051355861361843553886346595202176397242306806484428257673127404379992317313720081497784247272104417973128437434891704789765781545075376577262881862386274303916754590971889973131975773929543366926826983709887432601457201573108789969388855352515051988229606839761907408106777591421812388879703556456570465437973206192808725286317524241373899493429276888342049866244392961900789397030453435583293603513222100388914119659299262038374063472977868870523900745337906528455472852762757048669753118116273530360160701283376730597626811442510171026084746216832448007632890801424896516819513756965337459541395489921489162224200374163491248768949811226696415850407920897731221991362048041072923436479418615350405915979279562282483451827246793738027916014193757992706948887533668375096496427228680769345131739154051427578477625995751575914653675951916612442053469383357668213914754663667337084069455794446677333754234640895209909065624224452488634214744605388941349354236868962054676686556297438833401266136029651948504909048387471518843425907925232775881351940798070792357893535837659172622691396473212227207975167408912553280451052352206965038447692107331033034101392250886410056483045536434101500914656257159018708503858521477782867898026948521515694972473897146682475625629385257937899309094898501760134367657807450826456370363454251969116544777763734604371105830012558750988484815914385935995520746431431060452960639932190480733868436374142435525063171238274678416745615028098997444963844211827062860510358399411015796913215180827985481693240968463113307501145366688997419178988588210506441411425880872708107860347033953698037005371577322809053673147710893151503933326893610813977000574243369154111694233110490243489447344747259882639761792615405986092296066315619336294903090750243267475072599585797157823580861508480566825129010805156730794634877503490922276502560363513164307780983064771573704581588568608451111487995856881400603000232016327044593256218728296996678946761299932094105902041993434392849235027833563829190893268091782514853672175133374603594725897596612125538574411032110774201363708028853122883777294664178777495649496281840798656834015609268328239666830620348665214081298693285484946512728219015103066208808707390000790791983955159197007609648775955535024799496576722250887073116944171771549279125090968545275724081857871967643176498919189938438618600991128915897514060020646122945104592537628613454654122409006072349022890311970390850170254958635299967759674007197093582314163632474554803340364183845923939483969872973280462082140869112010944987303938419944839 j.val
  caps := ![cap_relativeHlawka330Band1Box0270_11,cap_relativeHlawka330Band1Box0270_12,cap_relativeHlawka330Band1Box0270_13,cap_relativeHlawka330Band1Box0270_15,cap_relativeHlawka330Band1Box0270_14,cap_relativeHlawka330Band1Box0270_1,cap_relativeHlawka330Band1Box0270_10,cap_relativeHlawka330Band1Box0271_7,cap_relativeHlawka330Band1Box0271_8,cap_relativeHlawka330Band1Box0271_9,cap_relativeHlawka330Band1Box0270_9]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0271_0 : ReplayLeaf 102 11 := (decodeReplayLeaf 16 3760172756513303320879165781057811960247544903039125977195879240660856571206328703785118315411116886222632603991419607755827709011608067487589550588361729618654847785756000457235054497674194625079822317823808066177886764703449929800025970378690816 (-780547945325899207551/180230000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0271_1 : ReplayLeaf 102 11 := (decodeReplayLeaf 16 3744414597451730752859137078263356043401846662932967826897849166507012800123377831026214371279670367499278010529815148465492981724580059427798234495644452132109983396454633187534301933761956872881006573343974079072867773774543831463133822667788416 (-7772768186923998849504493/1802300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0271_2 : ReplayLeaf 102 11 := (decodeReplayLeaf 16 3757599528068564834100277110370189099877288339781536165304155760671014421082058350454233606750410263669630399382500442393350358955368875409983792142514611960526903525845533039282682208319605713734820122961248534676795045803178005052999810194755843 (-39000689165999961133635249/9011500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0271_3 : ReplayLeaf 102 11 := (decodeReplayLeaf 16 3760396343372255413362830668565232363213448609276930190095021070788256109297440415402021065071366170041056473598600730270122311743292211176346359198252353814407777004453743362159968092375411532870456700060572218352413240541540042593775902121152773 (-2439357361316416146141147/563218750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0271_4 : ReplayLeaf 102 11 := (decodeReplayLeaf 16 3756808170199424967929543674035191339479263005360222689756456192517265508427659019236178620364422821546362917172342818421302605420035979126361825771917521011753218842182445558381313490892503833285671553163160999966472359661356067192755152917053568 (-3899247544656663388955973/901150000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0271_5 : ReplayLeaf 102 11 := (decodeReplayLeaf 16 3760305127018567993860420529333674353735998165453792202564158461776854549606635217922658530480100281448005623312615255054594634848738006404782334053902908731922041332263887253433891551299467232174790744597146955520113936190921926710623483778715909 (-39028771230635820606825717/9011500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0271_6 : ReplayLeaf 102 11 := (decodeReplayLeaf 16 3758971550178923686206159506431722790404527672368276517657689068784429568236056521520679418393929689958206952200405438730079164529559536547414074053922206576485458761452364601511740997084140181817877276597322560382757446065878209252507355112165637 (-19507464579049267523326821/4505750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0271_7 : ReplayLeaf 102 11 := (decodeReplayLeaf 16 3757718666732689458219262750544774216532581021031108016831128985157169709913873535174961972852045224067265433482119214492237498634829138208049106186361330011657892281767642383255134054392069798205749341324487324730582398554453266165162547303620736 (-3900192576669518514670973/901150000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0271_8 : ReplayLeaf 102 11 := (decodeReplayLeaf 16 3759579199041051197031993927793118901603719253810473529565122934552650039736995955778624439816869631993024176468116493687964355520841315088173593768749773612308112758859169480381494973147756146699616220024073226444510310109898225455000887465758977 (-9755308996238040894715863/2252875000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0271_9 : ReplayLeaf 102 11 := (decodeReplayLeaf 16 3759948023589369987756949065777926804830458376893054372952999480896753331979307318001617855862699958531706994375430762913528514500339065350908183541734944861465692072683673317554236562548262258538970215562909605729353611407281951335352057498849537 (-19512532013228356560351023/4505750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0271_10 : ReplayLeaf 102 11 := (decodeReplayLeaf 16 3760441743173648079159797575259250392761459250802198300490430108292118237854044879213550757341266798060075895594329207044871532744532110603076829766955204528538317371622846733262146159274144903576010307477062934175943097751088955923896037089763458 (-39030189046359340877453103/9011500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0271_11 : ReplayLeaf 102 11 := (decodeReplayLeaf 16 3759097591279863579508564779703030208068747338362639241663016886667092875780014028064390469605047852466384183248931196146037500814435688453568578694432212237299113221633188049341443595062098475370805828076637408996796290703467552584942709446693120 (-2438514875545016270288299/563218750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0271_12 : ReplayLeaf 102 11 := (decodeReplayLeaf 16 3759655282127607823182510650492244283442067235510068779605777225987693277208480566147550262129786209969935565426698276429014899045405044316464872349408491130742984532748518622119119993383577919345019798310245347730601339374868009148280997652353280 (-39022026537555670354709397/9011500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0271_13 : ReplayLeaf 102 11 := (decodeReplayLeaf 16 3760242275773152272474333673764437419551309669563147934250311997049808281529338945747750699438623724911930997919074536663037137829193262309378214050646465676359290651386741739651316420226769767486665535800311169459322580534298178036937985882476800 (-39028118487095683268822181/9011500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0271_14 : ReplayLeaf 102 11 := (decodeReplayLeaf 16 3760338519184595128853155029764864812188988792420731878202652322548391211048276596808407881187911914735317392210985185202345400239018797087775872615157601357395628651171437927835204024897218474664857979622884073019029242028154119422857957618860160 (-39029117676817429127209681/9011500000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0271 : ChartTree 102 11 :=
  .split 2 false
    (.split 1 true
      (.split 0 false
        (.leaf leaf_relativeHlawka330Band1Box0271_0)
        (.leaf leaf_relativeHlawka330Band1Box0271_1))
      (.leaf leaf_relativeHlawka330Band1Box0271_2))
    (.split 1 true
      (.split 0 true
        (.split 2 true
          (.split 1 false
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band1Box0271_3)
              (.leaf leaf_relativeHlawka330Band1Box0271_4))
            (.split 0 false
              (.split 2 false
                (.leaf leaf_relativeHlawka330Band1Box0271_5)
                (.leaf leaf_relativeHlawka330Band1Box0271_6))
              (.leaf leaf_relativeHlawka330Band1Box0271_7)))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band1Box0271_8)
            (.leaf leaf_relativeHlawka330Band1Box0271_9)))
        (.leaf leaf_relativeHlawka330Band1Box0271_10))
      (.split 0 false
        (.split 2 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band1Box0271_11)
            (.leaf leaf_relativeHlawka330Band1Box0271_12))
          (.leaf leaf_relativeHlawka330Band1Box0271_13))
        (.leaf leaf_relativeHlawka330Band1Box0271_14)))

private def supportIndex_relativeHlawka330Band1Box0271 {n : ℕ} (start : ℕ) (h : start+n≤102)
    (j : Fin n) : Fin 102 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0271_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0271.support (supportIndex_relativeHlawka330Band1Box0271 0 (by decide) j)).witness).Valid supportGridRelative539d160n64 (539/379:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0271_through102 : ∀ j : Fin 38, ((model_relativeHlawka330Band1Box0271.support (supportIndex_relativeHlawka330Band1Box0271 64 (by decide) j)).witness).Valid supportGridRelative539d160n64 (539/379:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0271 : ∀ j, ((model_relativeHlawka330Band1Box0271.support j).witness).Valid supportGridRelative539d160n64 (539/379:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0271 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0271_through64 a
    rwa [hEq] at hValid
  by_cases ht102 : j.val<102
  · let a : Fin 38 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0271 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0271_through102 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0271_0_valid : leaf_relativeHlawka330Band1Box0271_0.Valid model_relativeHlawka330Band1Box0271 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0271) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka330Band1Box0271_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0271_1_valid : leaf_relativeHlawka330Band1Box0271_1.Valid model_relativeHlawka330Band1Box0271 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0271) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka330Band1Box0271_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0271_2_valid : leaf_relativeHlawka330Band1Box0271_2.Valid model_relativeHlawka330Band1Box0271 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0271) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band1Box0271_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0271_3_valid : leaf_relativeHlawka330Band1Box0271_3.Valid model_relativeHlawka330Band1Box0271 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0271) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band1Box0271_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0271_4_valid : leaf_relativeHlawka330Band1Box0271_4.Valid model_relativeHlawka330Band1Box0271 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0271) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band1Box0271_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0271_5_valid : leaf_relativeHlawka330Band1Box0271_5.Valid model_relativeHlawka330Band1Box0271 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0271) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka330Band1Box0271_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0271_6_valid : leaf_relativeHlawka330Band1Box0271_6.Valid model_relativeHlawka330Band1Box0271 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0271) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0271_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0271_7_valid : leaf_relativeHlawka330Band1Box0271_7.Valid model_relativeHlawka330Band1Box0271 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0271) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band1Box0271_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0271_8_valid : leaf_relativeHlawka330Band1Box0271_8.Valid model_relativeHlawka330Band1Box0271 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0271) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false false) leaf_relativeHlawka330Band1Box0271_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0271_9_valid : leaf_relativeHlawka330Band1Box0271_9.Valid model_relativeHlawka330Band1Box0271 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0271) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false true) leaf_relativeHlawka330Band1Box0271_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0271_10_valid : leaf_relativeHlawka330Band1Box0271_10.Valid model_relativeHlawka330Band1Box0271 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0271) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka330Band1Box0271_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0271_11_valid : leaf_relativeHlawka330Band1Box0271_11.Valid model_relativeHlawka330Band1Box0271 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0271) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band1Box0271_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0271_12_valid : leaf_relativeHlawka330Band1Box0271_12.Valid model_relativeHlawka330Band1Box0271 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0271) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band1Box0271_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0271_13_valid : leaf_relativeHlawka330Band1Box0271_13.Valid model_relativeHlawka330Band1Box0271 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0271) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band1Box0271_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0271_14_valid : leaf_relativeHlawka330Band1Box0271_14.Valid model_relativeHlawka330Band1Box0271 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0271) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false true) leaf_relativeHlawka330Band1Box0271_14 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0271 : tree_relativeHlawka330Band1Box0271.Valid model_relativeHlawka330Band1Box0271 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨leaf_relativeHlawka330Band1Box0271_0_valid,leaf_relativeHlawka330Band1Box0271_1_valid⟩,leaf_relativeHlawka330Band1Box0271_2_valid⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0271_3_valid,leaf_relativeHlawka330Band1Box0271_4_valid⟩,⟨⟨leaf_relativeHlawka330Band1Box0271_5_valid,leaf_relativeHlawka330Band1Box0271_6_valid⟩,leaf_relativeHlawka330Band1Box0271_7_valid⟩⟩,⟨leaf_relativeHlawka330Band1Box0271_8_valid,leaf_relativeHlawka330Band1Box0271_9_valid⟩⟩,leaf_relativeHlawka330Band1Box0271_10_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band1Box0271_11_valid,leaf_relativeHlawka330Band1Box0271_12_valid⟩,leaf_relativeHlawka330Band1Box0271_13_valid⟩,leaf_relativeHlawka330Band1Box0271_14_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0271 (p : ℝ) (hpa : (269/80 : ℝ)≤p) (hpb : p≤(539/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (137637007/112643750 : ℝ) (4906074279/2252875000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0271.orders model_relativeHlawka330Band1Box0271.signs := by
    simpa only [model_relativeHlawka330Band1Box0271,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0271.orders model_relativeHlawka330Band1Box0271.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0271.orders model_relativeHlawka330Band1Box0271.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0271.caps j).Valid (269/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0270_11_valid
    · exact cap_relativeHlawka330Band1Box0270_12_valid
    · exact cap_relativeHlawka330Band1Box0270_13_valid
    · exact cap_relativeHlawka330Band1Box0270_15_valid
    · exact cap_relativeHlawka330Band1Box0270_14_valid
    · exact cap_relativeHlawka330Band1Box0270_1_valid
    · exact cap_relativeHlawka330Band1Box0270_10_valid
    · exact cap_relativeHlawka330Band1Box0271_7_valid
    · exact cap_relativeHlawka330Band1Box0271_8_valid
    · exact cap_relativeHlawka330Band1Box0271_9_valid
    · exact cap_relativeHlawka330Band1Box0270_9_valid
  have hExtra : model_relativeHlawka330Band1Box0271.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0271.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0271,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0271.signs i (model_relativeHlawka330Band1Box0271.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0271 p (269/80 : ℝ) (539/160:ℚ) (539/379:ℚ) supportGridRelative539d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative539d160n64,support_relativeHlawka330Band1Box0271,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0271 valid_relativeHlawka330Band1Box0271
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (269/80 : ℝ)≤p) (hb : p≤(539/160 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,1,0]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (137637007/112643750 : ℝ) (4906074279/2252875000 : ℝ) (720403/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band1Box0270 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band1Box0271 p ha hb X h he ht

#print axioms solution
