-- Prove2me | solution 1 for Hlawka320.b0r56p0
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T10:53:43.117583+00:00
-- url     : https://prove2.me/submissions/f0ca282a-bdb6-475c-b06b-87673bbd914e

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

def gridExponentsRelative2049d640n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10228026367246, 10228026367249), (10457651822253, 10457651822256), (10688863094969, 10688863094972),
  (10921647222576, 10921647222579), (11155991537952, 11155991537955), (11391883658716, 11391883658719), (11629311476843, 11629311476846),
  (11868263148792, 11868263148795), (12108727086123, 12108727086126), (12350691946571, 12350691946574), (12594146625552, 12594146625555),
  (12839080248066, 12839080248069), (13085482160987, 13085482160990), (13333341925702, 13333341925705), (13582649311088, 13582649311091),
  (13833394286808, 13833394286811), (14085567016900, 14085567016903), (14339157853651, 14339157853654), (14594157331738, 14594157331741),
  (14850556162613, 14850556162616), (15108345229134, 15108345229137), (15367515580418, 15367515580421), (15628058426902, 15628058426905),
  (15889965135612, 15889965135615), (16153227225620, 16153227225623), (16417836363686, 16417836363689), (16683784360065, 16683784360068),
  (16951063164487, 16951063164490), (17219664862282, 17219664862285), (17489581670665, 17489581670668), (17760805935150, 17760805935153),
  (18033330126106, 18033330126109), (18307146835439, 18307146835442), (18582248773390, 18582248773393), (18858628765460, 18858628765463),
  (19136279749432, 19136279749435), (19415194772512, 19415194772515), (19695366988562, 19695366988565), (19976789655429, 19976789655432),
  (20259456132375, 20259456132378), (20543359877584, 20543359877587), (20828494445760, 20828494445763), (21114853485805, 21114853485808),
  (21402430738570, 21402430738573), (21691220034685, 21691220034688), (21981215292458, 21981215292461), (22272410515839, 22272410515842),
  (22564799792455, 22564799792458), (22858377291702, 22858377291705), (23153137262898, 23153137262901), (23449074033497, 23449074033500),
  (23746182007354, 23746182007357), (24044455663047, 24044455663050), (24343889552245, 24343889552248), (24644478298130, 24644478298133),
  (24946216593863, 24946216593866), (25249099201098, 25249099201101), (25553120948537, 25553120948540), (25858276730527, 25858276730530),
  (26164561505703, 26164561505706), (26471970295659, 26471970295662), (26780498183671, 26780498183674), (27090140313442, 27090140313445),
  (27400891887893, 27400891887896)
]

def supportGridRelative2049d640n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative2049d640n64[i.val]!⟩

theorem supportGridValidRelative2049d640n64 : supportGridRelative2049d640n64.Valid (2049/1409:ℚ) (2049/1409:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (16/5 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (75580566273/312500000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1677567971093/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (388080566273/312500000000 : ℝ) ^ (16/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(388080566273/312500000000:ℚ)) (y:=(2:ℚ)) (p:=(16/5:ℚ)) ⟨388080566273, 312500000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (14096146091829/10000000000000 : ℝ) ^ (16/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14096146091829/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(16/5:ℚ)) ⟨14096146091829, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (16/5 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(58151/50000:ℚ),(2309949/1000000:ℚ),(709413/1000000:ℚ),(75580566273/312500000000:ℚ),(1677567971093/10000000000000:ℚ)⟩
private def cap_relativeHlawka320Band0BoxCap560000_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(322003/100000000:ℚ),(17527/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560000_0_valid : cap_relativeHlawka320Band0BoxCap560000_0.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560000_0) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(175277459/1250000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(175277459/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560000_1 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(17527/25000000:ℚ),(322003/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560000_1_valid : cap_relativeHlawka320Band0BoxCap560000_1.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560000_1) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(175277459/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(175277459/1250000000000:ℚ),(6442909721/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560000_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9996851311189/10000000000000:ℚ),(286949/50000000:ℚ),(80493/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560000_2_valid : cap_relativeHlawka320Band0BoxCap560000_2.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560000_2) (p:=(16/5:ℚ)) (caps:=![⟨(175277459/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(175277459/1250000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560000_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9996851311189/10000000000000:ℚ),(80493/25000000:ℚ),(286949/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560000_3_valid : cap_relativeHlawka320Band0BoxCap560000_3.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560000_3) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(175277459/1250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(175277459/1250000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560000_4 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9996851311189/10000000000000:ℚ),(70101/100000000:ℚ),(286949/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560000_4_valid : cap_relativeHlawka320Band0BoxCap560000_4.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560000_4) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(175277459/1250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(175277459/1250000000000:ℚ),(175277459/1250000000000:ℚ)⟩,⟨(175277459/1250000000000:ℚ),(6442909721/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560000_5 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9993703265323/10000000000000:ℚ),(573843/100000000:ℚ),(573843/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560000_5_valid : cap_relativeHlawka320Band0BoxCap560000_5.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560000_5) (p:=(16/5:ℚ)) (caps:=![⟨(175277459/1250000000000:ℚ),(175277459/1250000000000:ℚ)⟩,⟨(175277459/1250000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(175277459/1250000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560000_6 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9996851311189/10000000000000:ℚ),(286949/50000000:ℚ),(70101/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560000_6_valid : cap_relativeHlawka320Band0BoxCap560000_6.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560000_6) (p:=(16/5:ℚ)) (caps:=![⟨(175277459/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(175277459/1250000000000:ℚ),(175277459/1250000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(175277459/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560000_7 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(322003/100000000:ℚ),(322003/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560000_7_valid : cap_relativeHlawka320Band0BoxCap560000_7.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560000_7) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560000_8 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(19474990069/19531250000:ℚ),(262641/10000000:ℚ),(160859/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560000_8_valid : cap_relativeHlawka320Band0BoxCap560000_8.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560000_8) (p:=(16/5:ℚ)) (caps:=![⟨(6442909721/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560000_9 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(19474990069/19531250000:ℚ),(160859/50000000:ℚ),(262641/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560000_9_valid : cap_relativeHlawka320Band0BoxCap560000_9.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560000_9) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560000_10 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1474207/100000000:ℚ),(322003/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560000_10_valid : cap_relativeHlawka320Band0BoxCap560000_10.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560000_10) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560000_11 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(322003/100000000:ℚ),(1474207/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560000_11_valid : cap_relativeHlawka320Band0BoxCap560000_11.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560000_11) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560000_12 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(19474990069/19531250000:ℚ),(147291/10000000:ℚ),(262641/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560000_12_valid : cap_relativeHlawka320Band0BoxCap560000_12.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560000_12) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560000_13 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(19474990069/19531250000:ℚ),(262641/10000000:ℚ),(147291/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560000_13_valid : cap_relativeHlawka320Band0BoxCap560000_13.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560000_13) (p:=(16/5:ℚ)) (caps:=![⟨(6442909721/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560000_14 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1474207/100000000:ℚ),(1474207/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560000_14_valid : cap_relativeHlawka320Band0BoxCap560000_14.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560000_14) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band0BoxCap560000 : ChartReplay 64 119 15 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative2049d640n64 (by decide) (2049/1409:ℚ) 143056466172654598033036665015057600654503857161992945075452798103313019212167861663506678889770375601384557686095064263523783315756013139497239355802574480285718984610180364220265481298216982940942942930897340567732363367812816290979058467030984401144549960317986513757942988116289730529103698056753026302898873278211027392601873788375716405867787828352255813939096985117852649010550297146536824893110889320029497509017260334537311668206528458258613239153806985671663228986523087519856849134260318321176856171810811063808821370579273939128092749774708022480679361824775853603787106666695258994378597384251845737262327945457195793250014417582462186139269740292288940466667317403395388657858604683277610786006380858403039311475599796902680850432446008017910154596192432725825102374828367862336891315674754406338455631291821801488196236956818795393547663977526725393555654407455277944720512084004412662473024721245464615631603155207539191729205976512485588478928679398729934243975132853855136948713788654001347204569594847226665307515891148685392430870918892417265367709755617105008795325640794684777409488190398199384963240544379913811674030077461896483546335108096417822501214372288442935734751894609632660234122790621395914532067681528572866765084289721733841281987928837809567667780212300653914260334043447713132543501055945631801730415276280453583907414793424806389461657755120418604038751153273114109931370946623517700628651690235074149320768602988110737559045929732292458340404160220423904000285062965615879905684121800016867540718661339669806830332624732022247572859241883465329172116354696876576742177156941530546302836481063518219482607983799937907370573916092903887135701450651766656409065894850835453742308035805565570708618700589654306222166557383821990738135283621874196537559268500117886844398741412928968968519189433579436711319881525676217915680543353576932877955259742049110724836283195020286692001974018263539170857698819357575735525028566073173143850204750817222249377778397100392920765034566978891342305208078779251547649832984062207678990431011297354755074106196758199274129127539426945861655093248939590976334685268873047518487477020689575380404730109101773147179260844223573926730496876894042160618111662843537230377366936328977681859793485669295190560070033148495472521559024345422413293306997570413977721915764939543336084239379656686118549033839309978597908603623521115477732161652804354140987010392652599416499999022801302149170125127855442243440927318788806717754351360163816692559529569730425202373350244430702838281787954949269002565012916799854831893516642300461433484998189902610031055974301304564040790546056678790537652331889137664777197255012525782582966796683909592944063232424223279625496374427976741201043818116264252513383366823927040371334168724289754927990412336671090972530305382732805234337293172944799313710562720167991000389248702399034565630495186575137675747891728053049698880807307240330834813002440339523464813259344267239139085454375716118560849107782680130322720069891633980387387375486059920793253284241892499223982942694168925428 j.val
  caps := ![cap_relativeHlawka320Band0BoxCap560000_0,cap_relativeHlawka320Band0BoxCap560000_1,cap_relativeHlawka320Band0BoxCap560000_2,cap_relativeHlawka320Band0BoxCap560000_3,cap_relativeHlawka320Band0BoxCap560000_4,cap_relativeHlawka320Band0BoxCap560000_5,cap_relativeHlawka320Band0BoxCap560000_6,cap_relativeHlawka320Band0BoxCap560000_7,cap_relativeHlawka320Band0BoxCap560000_8,cap_relativeHlawka320Band0BoxCap560000_9,cap_relativeHlawka320Band0BoxCap560000_10,cap_relativeHlawka320Band0BoxCap560000_11,cap_relativeHlawka320Band0BoxCap560000_12,cap_relativeHlawka320Band0BoxCap560000_13,cap_relativeHlawka320Band0BoxCap560000_14]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0BoxCap560000_0 : ReplayLeaf 119 15 := (decodeReplayLeaf 16 3453728316716031358879528144483001423564814132197352327692267168540068437582185052193364062690012381968992073943866712011276560688532182497886175196242903840308118829113959591967963734741827851525915184084641603943232775223668894889396727790555267 (-7955781780391557/2000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560000_1 : ReplayLeaf 119 15 := (decodeReplayLeaf 16 3453776347257493142603759036536285291713975978380283055600893128687248082048862183653811715980953571909539107679583211414884862001073986612780559959076972080336218131200392146918409670083024108194740453474122810308390507092727130516041836387397763 (-497243274337829811/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560000_2 : ReplayLeaf 119 15 := (decodeReplayLeaf 16 3453853810831412691385816417534700738652443475816033514257949946559983027689031265482895359535179627060763371428508494655640877162658622542654982283555055928953782033931375164710887711589002547135120735928136663898387603266654556662727681948479619 (-994508860227549519/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560000_3 : ReplayLeaf 119 15 := (decodeReplayLeaf 16 3453877070741133454934207213231128141116523151759077057281559215899963328105290866296296369157614781028511454013913990318796507345365881359490436296860932585619769982580115203381505686981988867152863358678951377818493084571427658533435830250188931 (-15539305832535477/3906250000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560000_4 : ReplayLeaf 119 15 := (decodeReplayLeaf 16 3453905722365649675488119073424356266497823058265915274915710956073603607955812845181062347208911590530126112849210545494039925287859069527798492329832920683860474132057850518925751201291432379120357431566576139108819790165889663746627317235646723 (-497261912229479529/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560000_5 : ReplayLeaf 119 15 := (decodeReplayLeaf 16 3453631031427333085445225624889295489657701102047793589184550502501523883154414212901636088700807383774949932998523322267312036239854198707306190455141181070166234437577566609322271985299355152793957184456331605109236050625281067500494649723461761 (-9944447190938193/2500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560000_6 : ReplayLeaf 119 15 := (decodeReplayLeaf 16 3453867172907209310813565914900499965755485416548986370834263959381783066230585241951337013157381860996026939913810769341481499112790488599536122441155741808158700901200400241468653302605718195028122222231890380229478693520219617728911915554111749 (-497256360956198283/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560000_7 : ReplayLeaf 119 15 := (decodeReplayLeaf 16 3453560652618748429468863634672010719876653093216583679684444543105813577948928712085349099154817135858801029506006546920657220219538879930044422062062778374410025799719391775159254309566207797827229866360537241219912485765596789577724661291786369 (-497212232504495379/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560000_8 : ReplayLeaf 119 15 := (decodeReplayLeaf 16 3453873632546191732531675544056124839502934762021211770347475352882035032877430719166207548301874847493244633766863732063081850661980321387420689486800850918141244118529669560566633696833970345235736006913178796677368782452198219710265998418051333 (-994514587239095211/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560000_9 : ReplayLeaf 119 15 := (decodeReplayLeaf 16 3453637855723354235922599520537315741051790863114877855477891046165386324503708952073758132409708115160115115073837712694524096057664472929072778845696929691641266210868103597116398729950832030007916610441362974138595332221602694834937057725751425 (-994446707528874699/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560000_10 : ReplayLeaf 119 15 := (decodeReplayLeaf 16 3453662313791918292076813597787112384853542058561022921415717203666439605015059388721501104152357218438418478279051448338760889203149301983990752237110161587081305323742709753190739041666646668316448115083842564748555743626215301225575648101859589 (-994453738197610719/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560000_11 : ReplayLeaf 119 15 := (decodeReplayLeaf 16 3453735557762954642938794593006010552167020660414327335980669978021219430625556591361028235873135986234573230149227182460867262655667411851476108005002175309672886212982432207154801918833502964479375145095478837598414271266590439688571842974122245 (-198894966800838309/50000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560000_12 : ReplayLeaf 119 15 := (decodeReplayLeaf 16 3448939744663693667405945934262168205185746453114465229720170756687905500550453428499470423136365773827650184688627433526227048277170760040872483249788406757430211501472552872055921410490873438902013179052375914253746891383745305486285335958323463 (-993093892919771619/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560000_13 : ReplayLeaf 119 15 := (decodeReplayLeaf 16 3447995647588951093275523301986171168635994768074148037523286244635250114603459962510599965490455348163536695089789107610713938671472675247455368856676600023322720760708386079045050630730634521811120269208593036497317962479861765825789696869597447 (-3971288247025179/1000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560000_14 : ReplayLeaf 119 15 := (decodeReplayLeaf 16 3453319562221909142936524803001883350115041432803100766088012152930504482456523326304351406057072291746181252716645164426168115418684724641852177159192086313134664094016996632390371494477038684892237988304553289321049092351151505486577076969603200 (-2485887582734199/625000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560000_15 : ReplayLeaf 119 15 := (decodeReplayLeaf 16 3446305358024078324222318553504728597903683518090508986475241271797250248342752872753191002206131710800343247060744064330161206108105187540494427749149730993448215648188270500393993446180445190922439281965962860930164198875083063551255745778364544 (-992335354028528619/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560000_16 : ReplayLeaf 119 15 := (decodeReplayLeaf 16 3449227797677808159412286835067382873775780655991933369063645453626865377135535157521578705429072226314460841841051486527428945468675709336904712680230492683346636912786179759467831291152353371773489361257203760068122021614061194092668945968070922 (-993176841209000991/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560000_17 : ReplayLeaf 119 15 := (decodeReplayLeaf 16 3453785541824269550200876761345816136270515107889073386741557375920246126983533523337924774365096795802143515777004536602617287941209385018323206858631965752205800190450958293205154996278188040771128740476775960433924215729516659171324127886377226 (-994489211406646341/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560000_18 : ReplayLeaf 119 15 := (decodeReplayLeaf 16 3452943053828833920845823309305850317739085697435044669653686606426224901323567918964135075960141362617467140958236351872730079786023706807070904850952621474553958217314707687743805809655007035419908111797294269615258373639189538147272552222789762 (-39769864673706843/10000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560000_19 : ReplayLeaf 119 15 := (decodeReplayLeaf 16 3448878820891199298049851965002443603121865232926828097307607008082754743009927489555159739694308642648574613378201850850794769703236650246202882368021579758483056263999617098216259409746269801829109782143433814203757781497781912628536045504684162 (-993076343149791681/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560000_20 : ReplayLeaf 119 15 := (decodeReplayLeaf 16 3451041810166727600948838164330345288582833424078536531539763795979332193155650040842522431661507627030364797772132575540919036578837348360930779166325087467820093439680166114585134751562840040597857096662681147561718179067341063227840645856206978 (-993699156597382497/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560000_21 : ReplayLeaf 119 15 := (decodeReplayLeaf 16 3447229893853356338119930772156409359455075951093663121342440190483939324430725011893613559998056969922571363960216962512106526619812648994202544579924804442226127509988181449263770093883031801178221247275495320365629252627710844087204134350704770 (-992601562911581703/250000000000000000:ℚ) true)

private def tree_relativeHlawka320Band0BoxCap560000 : ChartTree 119 15 :=
  .split 0 true
    (.split 1 false
      (.split 2 true
        (.split 0 false
          (.split 1 true
            (.split 2 false
              (.split 0 true
                (.split 1 true
                  (.split 2 false
                    (.leaf leaf_relativeHlawka320Band0BoxCap560000_0)
                    (.leaf leaf_relativeHlawka320Band0BoxCap560000_1))
                  (.split 2 false
                    (.leaf leaf_relativeHlawka320Band0BoxCap560000_2)
                    (.leaf leaf_relativeHlawka320Band0BoxCap560000_3)))
                (.split 1 false
                  (.split 2 false
                    (.leaf leaf_relativeHlawka320Band0BoxCap560000_4)
                    (.split 0 false
                      (.leaf leaf_relativeHlawka320Band0BoxCap560000_5)
                      (.leaf leaf_relativeHlawka320Band0BoxCap560000_6)))
                  (.split 2 false
                    (.split 0 false
                      (.leaf leaf_relativeHlawka320Band0BoxCap560000_7)
                      (.leaf leaf_relativeHlawka320Band0BoxCap560000_8))
                    (.split 0 false
                      (.leaf leaf_relativeHlawka320Band0BoxCap560000_9)
                      (.split 1 true
                        (.leaf leaf_relativeHlawka320Band0BoxCap560000_10)
                        (.leaf leaf_relativeHlawka320Band0BoxCap560000_11))))))
              (.leaf leaf_relativeHlawka320Band0BoxCap560000_12))
            (.leaf leaf_relativeHlawka320Band0BoxCap560000_13))
          (.split 1 true
            (.leaf leaf_relativeHlawka320Band0BoxCap560000_14)
            (.leaf leaf_relativeHlawka320Band0BoxCap560000_15)))
        (.leaf leaf_relativeHlawka320Band0BoxCap560000_16))
      (.leaf leaf_relativeHlawka320Band0BoxCap560000_17))
    (.split 2 true
      (.split 1 false
        (.split 1 true
          (.leaf leaf_relativeHlawka320Band0BoxCap560000_18)
          (.leaf leaf_relativeHlawka320Band0BoxCap560000_19))
        (.leaf leaf_relativeHlawka320Band0BoxCap560000_20))
      (.leaf leaf_relativeHlawka320Band0BoxCap560000_21))

private def supportIndex_relativeHlawka320Band0BoxCap560000 {n : ℕ} (start : ℕ) (h : start+n≤119)
    (j : Fin n) : Fin 119 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band0BoxCap560000_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560000.support (supportIndex_relativeHlawka320Band0BoxCap560000 0 (by decide) j)).witness).Valid supportGridRelative2049d640n64 (2049/1409:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560000_through119 : ∀ j : Fin 55, ((model_relativeHlawka320Band0BoxCap560000.support (supportIndex_relativeHlawka320Band0BoxCap560000 64 (by decide) j)).witness).Valid supportGridRelative2049d640n64 (2049/1409:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560000 : ∀ j, ((model_relativeHlawka320Band0BoxCap560000.support j).witness).Valid supportGridRelative2049d640n64 (2049/1409:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560000 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560000_through64 a
    rwa [hEq] at hValid
  by_cases ht119 : j.val<119
  · let a : Fin 55 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560000 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560000_through119 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band0BoxCap560000_0_valid : leaf_relativeHlawka320Band0BoxCap560000_0.Valid model_relativeHlawka320Band0BoxCap560000 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560000) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560000_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560000_1_valid : leaf_relativeHlawka320Band0BoxCap560000_1.Valid model_relativeHlawka320Band0BoxCap560000 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560000) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560000_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560000_2_valid : leaf_relativeHlawka320Band0BoxCap560000_2.Valid model_relativeHlawka320Band0BoxCap560000 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560000) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 true true).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560000_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560000_3_valid : leaf_relativeHlawka320Band0BoxCap560000_3.Valid model_relativeHlawka320Band0BoxCap560000 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560000) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 true true).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560000_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560000_4_valid : leaf_relativeHlawka320Band0BoxCap560000_4.Valid model_relativeHlawka320Band0BoxCap560000 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560000) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560000_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560000_5_valid : leaf_relativeHlawka320Band0BoxCap560000_5.Valid model_relativeHlawka320Band0BoxCap560000 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560000) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 2 false true).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560000_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560000_6_valid : leaf_relativeHlawka320Band0BoxCap560000_6.Valid model_relativeHlawka320Band0BoxCap560000 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 2 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560000) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 2 false true).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560000_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560000_7_valid : leaf_relativeHlawka320Band0BoxCap560000_7.Valid model_relativeHlawka320Band0BoxCap560000 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false true).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560000) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false true).bisect 2 false false).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560000_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560000_8_valid : leaf_relativeHlawka320Band0BoxCap560000_8.Valid model_relativeHlawka320Band0BoxCap560000 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false true).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560000) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false true).bisect 2 false false).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560000_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560000_9_valid : leaf_relativeHlawka320Band0BoxCap560000_9.Valid model_relativeHlawka320Band0BoxCap560000 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false true).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560000) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false true).bisect 2 false true).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560000_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560000_10_valid : leaf_relativeHlawka320Band0BoxCap560000_10.Valid model_relativeHlawka320Band0BoxCap560000 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560000) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560000_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560000_11_valid : leaf_relativeHlawka320Band0BoxCap560000_11.Valid model_relativeHlawka320Band0BoxCap560000 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560000) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560000_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560000_12_valid : leaf_relativeHlawka320Band0BoxCap560000_12.Valid model_relativeHlawka320Band0BoxCap560000 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560000) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560000_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560000_13_valid : leaf_relativeHlawka320Band0BoxCap560000_13.Valid model_relativeHlawka320Band0BoxCap560000 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560000) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560000_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560000_14_valid : leaf_relativeHlawka320Band0BoxCap560000_14.Valid model_relativeHlawka320Band0BoxCap560000 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560000) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560000_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560000_15_valid : leaf_relativeHlawka320Band0BoxCap560000_15.Valid model_relativeHlawka320Band0BoxCap560000 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560000) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560000_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560000_16_valid : leaf_relativeHlawka320Band0BoxCap560000_16.Valid model_relativeHlawka320Band0BoxCap560000 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560000) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560000_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560000_17_valid : leaf_relativeHlawka320Band0BoxCap560000_17.Valid model_relativeHlawka320Band0BoxCap560000 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560000) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560000_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560000_18_valid : leaf_relativeHlawka320Band0BoxCap560000_18.Valid model_relativeHlawka320Band0BoxCap560000 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560000) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560000_18 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560000_19_valid : leaf_relativeHlawka320Band0BoxCap560000_19.Valid model_relativeHlawka320Band0BoxCap560000 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560000) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560000_19 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560000_20_valid : leaf_relativeHlawka320Band0BoxCap560000_20.Valid model_relativeHlawka320Band0BoxCap560000 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560000) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560000_20 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560000_21_valid : leaf_relativeHlawka320Band0BoxCap560000_21.Valid model_relativeHlawka320Band0BoxCap560000 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560000) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560000_21 (by decide +kernel)

private theorem valid_relativeHlawka320Band0BoxCap560000 : tree_relativeHlawka320Band0BoxCap560000.Valid model_relativeHlawka320Band0BoxCap560000 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560000_0_valid,leaf_relativeHlawka320Band0BoxCap560000_1_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560000_2_valid,leaf_relativeHlawka320Band0BoxCap560000_3_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560000_4_valid,⟨leaf_relativeHlawka320Band0BoxCap560000_5_valid,leaf_relativeHlawka320Band0BoxCap560000_6_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560000_7_valid,leaf_relativeHlawka320Band0BoxCap560000_8_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560000_9_valid,⟨leaf_relativeHlawka320Band0BoxCap560000_10_valid,leaf_relativeHlawka320Band0BoxCap560000_11_valid⟩⟩⟩⟩⟩,leaf_relativeHlawka320Band0BoxCap560000_12_valid⟩,leaf_relativeHlawka320Band0BoxCap560000_13_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560000_14_valid,leaf_relativeHlawka320Band0BoxCap560000_15_valid⟩⟩,leaf_relativeHlawka320Band0BoxCap560000_16_valid⟩,leaf_relativeHlawka320Band0BoxCap560000_17_valid⟩,⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560000_18_valid,leaf_relativeHlawka320Band0BoxCap560000_19_valid⟩,leaf_relativeHlawka320Band0BoxCap560000_20_valid⟩,leaf_relativeHlawka320Band0BoxCap560000_21_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band0BoxCap560000 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(2049/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0BoxCap560000.orders model_relativeHlawka320Band0BoxCap560000.signs := by
    simpa only [model_relativeHlawka320Band0BoxCap560000,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0BoxCap560000.orders model_relativeHlawka320Band0BoxCap560000.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0BoxCap560000.orders model_relativeHlawka320Band0BoxCap560000.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0BoxCap560000.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0BoxCap560000_0_valid
    · exact cap_relativeHlawka320Band0BoxCap560000_1_valid
    · exact cap_relativeHlawka320Band0BoxCap560000_2_valid
    · exact cap_relativeHlawka320Band0BoxCap560000_3_valid
    · exact cap_relativeHlawka320Band0BoxCap560000_4_valid
    · exact cap_relativeHlawka320Band0BoxCap560000_5_valid
    · exact cap_relativeHlawka320Band0BoxCap560000_6_valid
    · exact cap_relativeHlawka320Band0BoxCap560000_7_valid
    · exact cap_relativeHlawka320Band0BoxCap560000_8_valid
    · exact cap_relativeHlawka320Band0BoxCap560000_9_valid
    · exact cap_relativeHlawka320Band0BoxCap560000_10_valid
    · exact cap_relativeHlawka320Band0BoxCap560000_11_valid
    · exact cap_relativeHlawka320Band0BoxCap560000_12_valid
    · exact cap_relativeHlawka320Band0BoxCap560000_13_valid
    · exact cap_relativeHlawka320Band0BoxCap560000_14_valid
  have hExtra : model_relativeHlawka320Band0BoxCap560000.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0BoxCap560000.extra.bound := by
    simp only [model_relativeHlawka320Band0BoxCap560000,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0BoxCap560000.signs i (model_relativeHlawka320Band0BoxCap560000.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0BoxCap560000 p (16/5 : ℝ) (2049/640:ℚ) (2049/1409:ℚ) supportGridRelative2049d640n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative2049d640n64,support_relativeHlawka320Band0BoxCap560000,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0BoxCap560000 valid_relativeHlawka320Band0BoxCap560000
private def model_relativeHlawka320Band0BoxCap560001 : ChartReplay 64 175 14 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative2049d640n64 (by decide) (2049/1409:ℚ) 1809827253353195560297011229545198023094438973277487852765643760597879537410113861020386641033141948995330016573195314501300171062881944452806342655698305648087961278994870367651666552417991999449138198131503653897681125855359792243999649039020305827789560553534706242267338012907718348279721155070680602361543808085033052023889574363600089642513070285254715729871758013975178105944375321636415667677138170121404493024938937650235337922770352591475728419668681676107824064158641473246494833689285002999188864283193944902331043807801314337206473558631023945323029431407884219980429106972993000506147240469306111461435210182304729064270218527547842904357127552720610479221064017161014205719916131489146618160400877137380552015602827737706271539228854712795843346236289317925563851837789097571274192659002851583556050074093636978625204878301972898250454136013573915802134154888594427961451209601046871146602580862431626890358730839739095265561498651276840966628762572090672259530355662437185758682339911226490737668450684439323603588968766743991393531225564086195751217165862632247484386131631587728928624816269051181110185279392389106006015735836954288710976804415413962817064035052547554181850881549973148690909889598082903126928130076634793509950887238571163067473230415718491833614166211643559243619664923500505346604795398393282814986251790346468153046544741035760976693157682782758419296252720400282206284513566732429991768891854708663579397205858468529369688516856678850396452109687562973864363995285387755002395976224082631199882067233552257817658333739148382427613999879394395690860849793384471606165117140739699832080989950504562590845790873717815618154772643505351787356908693809703408993577658113655779810262294892896027091713689624785147497971108309253068915756540780536033880438947860852760210386105029896588232455119002207265913261795064591058920280761012842876320786750446914799160924091448782794017029427223263417370992332825948347185539801563963892417435320195321429682543690752277907908624763974647495083117772578252014845753458798291217238533996467153246403649339624065506450295579193508702568716401097462962571595929689958550427653588192064969755201528920715848707027620981838519749989049769193430326600835267559213365148832980895402196927698696972961197022421987201682487856508148174583946107565955097867347601198589906859331926796287221499402402320822965195834138399282585269044575160607021539194105348625166371146473698729431558048937013656630134341129845011630399035832047874413847623971500507063940129945651030513058012323025249972997983857889127886547031211936617582318227375722560199906270056543094631265095642160737844315241649367356929585687610803676759868224546140939372665816800199967351603748291264527992166472455622033119953235061032105877943652071096011554455778793075314838683223110582989549723207100802823246349385565022480619773215767738896867287190573205562270411295355427626071747328483212517168656908737721826206366326560606083915274541781888887493931180119751013929087301767885439199972501713026124599819160810852794732657883006147313877080202387920958906888290019284225513465954339515685511415306266296519738595111107049568659544409743929546130161674748098111880178497885530486857529126004880138137685282958373964783168520270935633561099604195315193075385184610515635058043909364608235428695693922910972834312262039832760478130692865908202740427997888461992085177964089097750693199741131497737525368389381128974441327094869423731674769675863842701470182939991613461193380473428946612387055433453830951813926052054056244240266052910862518070364151532360874655488383949643034078857263451481604435899118005159958434102456607809291033593128421215299840014073712128319841973120834388563945335930425718577696996809462950111637142468907468299287449063872347132804128275908692491468886716506120016686608160095215400065780043411387506772124979057103350443194045622220959835543528120818287021470960632776522487379712062499084671763092081046827725889722807377058098224766164066941222113537416680402451567082532064841241004071758592603106136140283951964490470782853718143494087946669050633321028037865330713679180411774423007614166234409715107679190891687873858249444768149418559010321066639986149582170481540766308978605614040010599402101019883405025366535662159929162616843168630102400943611485324543785492744860909706386244272634292064050145275829608249805289220281481385040665274622885287025007269954639955561881216910996568749006651339289451916209598885466845829451891185682370858730154522919275505 j.val
  caps := ![cap_relativeHlawka320Band0BoxCap560000_1,cap_relativeHlawka320Band0BoxCap560000_7,cap_relativeHlawka320Band0BoxCap560000_2,cap_relativeHlawka320Band0BoxCap560000_0,cap_relativeHlawka320Band0BoxCap560000_6,cap_relativeHlawka320Band0BoxCap560000_3,cap_relativeHlawka320Band0BoxCap560000_5,cap_relativeHlawka320Band0BoxCap560000_9,cap_relativeHlawka320Band0BoxCap560000_8,cap_relativeHlawka320Band0BoxCap560000_10,cap_relativeHlawka320Band0BoxCap560000_13,cap_relativeHlawka320Band0BoxCap560000_12,cap_relativeHlawka320Band0BoxCap560000_11,cap_relativeHlawka320Band0BoxCap560000_14]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0BoxCap560001_0 : ReplayLeaf 175 14 := (decodeReplayLeaf 16 3453867641751974565695011344046275170664851504307711970517681353537937712007796382249613997116749522045646326245872446796466886131177516333611580516175656135567942536447347813354693504570510271799186312348215063112477435006168335706589845055320193 (-39780514222012137/10000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560001_1 : ReplayLeaf 175 14 := (decodeReplayLeaf 16 3453793277762888837327040751703201879377469756171979941161181662091017533522399311076433184775259246974233263092752482001973465406809775258251569663334922700984126306343317831680922046315442842995023606921461453028470585520236374087983249438068865 (-497245712628589293/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560001_2 : ReplayLeaf 175 14 := (decodeReplayLeaf 16 3453909342889111417111186342620273144305832898918392156676917493012480332607174283729573717658138703376441677810063438767206197621811592035998199719467517526076153066256745613591744260106843282953622462830960906677628870683252961559538330293682305 (-497262420600793971/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560001_3 : ReplayLeaf 175 14 := (decodeReplayLeaf 16 3453927185037105277838469305066175191151168876178927498302435364668455076225971947849159941945612037285481266576454746225114348491166735278642889455675973846838747770309434102487212565989217114604206352694451199459676002245536526769282857927639298 (-19890599990103873/5000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560001_4 : ReplayLeaf 175 14 := (decodeReplayLeaf 16 3453735141012052676625883666038425944437675374168792392077152294981817650285724728717983145722926950007483341864414099475563183219131648930189652407072591702156800829048873573923561407600957623477135234741675078072121194451621777368430997188706435 (-497237344780299171/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560001_5 : ReplayLeaf 175 14 := (decodeReplayLeaf 16 3453873632546191176857860890680737981966436349456799878998873252100741356766227478858508238437311054590301384058065571904158726148962285880397834886102842178593627637263420201237806389264674924696144091074509031149014447673766933358176353257193734 (-994514593216010589/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560001_6 : ReplayLeaf 175 14 := (decodeReplayLeaf 16 3453777389134747772585401630096386246018446415200788835539679167746030687060687609759293708714395661584909997167463933961816854777854496524293156028638387551937639896044481020294389323710762833954516082143612578168995941233663992400006821824901251 (-39779474518583181/10000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560001_7 : ReplayLeaf 175 14 := (decodeReplayLeaf 16 3453688933755787096603447376559295061072305170743806840717175295737620980208466845775162064611461588873428545714853056730723706453249527133009958182020705899750927697133663178295503964031617434629852300544637274125865692477967888939716759572381958 (-248615349030128889/62500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560001_8 : ReplayLeaf 175 14 := (decodeReplayLeaf 16 3453727222744913455925071085139578001023015283421743007615612105827395272619617937669760132571000842156778892826373224356533749305431687833734720741719158309351659498177730429860583673699513363163151048632236611826082424382157679521700268944851206 (-124309050993971991/31250000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560001_9 : ReplayLeaf 175 14 := (decodeReplayLeaf 16 3453603551914728821685785141324581366818385473539708132473965442410958601786664373872847656634779779532552434454102032008805384656341213299024592646358995782752547187512083137147309509081164548742890216844737112382410044033905806625948876311601283 (-497218395677878371/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560001_10 : ReplayLeaf 175 14 := (decodeReplayLeaf 16 3453745924441642700931766643723810241566865336251736918430621589765567500594938318271143529952551038461611583593214440615177328698736144010818879682441949394956989012329380319091712871680767313869781744769576590917116373429702467851720060735271043 (-994477817857732803/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560001_11 : ReplayLeaf 175 14 := (decodeReplayLeaf 16 3453641632528403908522988171678681769939065897651912055501648355806494399059811548524162127535591121997782240414871239624916553474219669980828395711268755256292979756190307167806712074822809944537451891363731956977217014431213087076565522523512963 (-39777911063657841/10000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560001_12 : ReplayLeaf 175 14 := (decodeReplayLeaf 16 3453777024477708494444048719138950587346051722006973988710149027444491418520004031896697503832446858814545611918437925172258564530232982296147665975413977898472438015304584693291707347603981884213068616732031957157554783034647984905331914528456966 (-248621687482961391/62500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560001_13 : ReplayLeaf 175 14 := (decodeReplayLeaf 16 3453818178629286443940634877985649657120856279049047588935316534053988114614892307579099411647960446581754320562275997145576199362165438549337593162397220009615141937790055839156885721058711974471094885090712153840261528486582270866240524365005062 (-994498614232723239/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560001_14 : ReplayLeaf 175 14 := (decodeReplayLeaf 16 3453765954531872906256512767490491170681800434169401348528703553042833025288157051047202029651981068175319517958259030017879871971232834185573040365623295821431434008973587570808851157679194674957038496423210560246528220404873996125299907104538886 (-39779342562624531/10000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560001_15 : ReplayLeaf 175 14 := (decodeReplayLeaf 16 3448957117966923458899331652726119191681915787848238617875174848297588849456919133181416832441738881738894782990323025337394508963048295837471750216023483116609472545529244473643333733801273860867864815242927001958892005586893826562756667733901569 (-993098901545613987/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560001_16 : ReplayLeaf 175 14 := (decodeReplayLeaf 16 3452977071121214002308787602245153736923155620557417070397323612913673005603193371006664345731211459581025110411210121989336086658998672330138001086261954175527022709750740289381898931747166526448512227060802866140714010707509524318301698965307649 (-31070513066005587/7812500000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560001_17 : ReplayLeaf 175 14 := (decodeReplayLeaf 16 3448206445404596545743969335307144494011657508962903636336742548084231063665071787491411381998439101482101466263248985685032861310680792953830664285183798507344425764029957573820574811277030595383687098605930436079663279279487261295149043132596481 (-124110342545807589/31250000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560001_18 : ReplayLeaf 175 14 := (decodeReplayLeaf 16 3453105274117458816821638635126332978462361288559798626951056822793283729053374308749137737620361007665458812815000647617014327196096498153244523218759437975971825429744931267637318853134993844740351311889784954077754614622604147354290119751344256 (-497146660267335711/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560001_19 : ReplayLeaf 175 14 := (decodeReplayLeaf 16 3451981427169273729244373198908909298914210671164796867688190513187261764596817685597036985271124622378755633364047246073869401618049694115414356673062499988155556392415559772125469337071042356242970393464079605454977925757771816584633027725492352 (-248492428338492597/62500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560001_20 : ReplayLeaf 175 14 := (decodeReplayLeaf 16 3450494121340633183418506114183048677871918202080198116718741710923712803131209178872214607743297799200926155617912559008584111889449919359052581927760287516786866419898939069250532753549167981506040338972821131708793992054443007002434326821011720 (-496770746730803391/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560001_21 : ReplayLeaf 175 14 := (decodeReplayLeaf 16 3453345192402385609085989277777156570823781038576649957426681334932808290876968237902858923656867532810877963839534993873229302901270225822202851230640258217576534127591031601629005642609987758308013220204618835274548751420075734005149558488367361 (-497181200350650039/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560001_22 : ReplayLeaf 175 14 := (decodeReplayLeaf 16 3453103372691468302618415621535167312638426394468172295682708214397665162348269336344633951631689877715330129832148266577286576147482097484435011054519196125813130413746663417065108333791392310669741443065391418595266975299764110205964853692793096 (-994292794258918209/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560001_23 : ReplayLeaf 175 14 := (decodeReplayLeaf 16 3453180471608348661216391969681633538154034615764090447217185636758413383125060863754675555271501540482269373013328144902482001883836841007483131909028282391604665796938614570628233053708745070118383424990514946596706218823732287541282561267953794 (-994314994473768441/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560001_24 : ReplayLeaf 175 14 := (decodeReplayLeaf 16 3451693582530610094025018712586025220834553052007317615737538006075836842591873135581044408446735241353247483904016682196906499660024270236818078187073591011418659476868323805687044390034278596429273131900788828596186571080218075862003456294445186 (-248471708149068501/62500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560001_25 : ReplayLeaf 175 14 := (decodeReplayLeaf 16 3451607236953090583300717009408260085019542194746996659389421020045325422931300674923992438401014097742096470147197866406009265378036553035419448177366337561026410372695656469439012611328135224887290921151179631758604766406345103390699095918116994 (-248465491972753947/62500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560001_26 : ReplayLeaf 175 14 := (decodeReplayLeaf 16 3452187692818859658359019191413896619783361390817379466047883094318381803512872343986279476519096824138212123452089911514988722839313493766247499009993847604074894373022795324006630277829350217394877025474095874831302722003487300588883032719163661 (-15531704888307423/3906250000000000:ℚ) true)

private def tree_relativeHlawka320Band0BoxCap560001 : ChartTree 175 14 :=
  .split 2 true
    (.split 0 true
      (.split 1 false
        (.split 0 false
          (.split 2 false
            (.split 1 true
              (.split 0 false
                (.split 2 false
                  (.leaf leaf_relativeHlawka320Band0BoxCap560001_0)
                  (.split 1 false
                    (.leaf leaf_relativeHlawka320Band0BoxCap560001_1)
                    (.leaf leaf_relativeHlawka320Band0BoxCap560001_2)))
                (.split 2 false
                  (.split 1 true
                    (.leaf leaf_relativeHlawka320Band0BoxCap560001_3)
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560001_4)
                      (.leaf leaf_relativeHlawka320Band0BoxCap560001_5)))
                  (.split 1 false
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560001_6)
                      (.split 2 true
                        (.leaf leaf_relativeHlawka320Band0BoxCap560001_7)
                        (.leaf leaf_relativeHlawka320Band0BoxCap560001_8)))
                    (.split 0 true
                      (.split 1 true
                        (.leaf leaf_relativeHlawka320Band0BoxCap560001_9)
                        (.split 2 true
                          (.leaf leaf_relativeHlawka320Band0BoxCap560001_10)
                          (.leaf leaf_relativeHlawka320Band0BoxCap560001_11)))
                      (.split 1 true
                        (.leaf leaf_relativeHlawka320Band0BoxCap560001_12)
                        (.split 2 true
                          (.leaf leaf_relativeHlawka320Band0BoxCap560001_13)
                          (.leaf leaf_relativeHlawka320Band0BoxCap560001_14)))))))
              (.leaf leaf_relativeHlawka320Band0BoxCap560001_15))
            (.split 1 true
              (.leaf leaf_relativeHlawka320Band0BoxCap560001_16)
              (.leaf leaf_relativeHlawka320Band0BoxCap560001_17)))
          (.split 1 true
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band0BoxCap560001_18)
              (.leaf leaf_relativeHlawka320Band0BoxCap560001_19))
            (.leaf leaf_relativeHlawka320Band0BoxCap560001_20)))
        (.split 0 false
          (.leaf leaf_relativeHlawka320Band0BoxCap560001_21)
          (.leaf leaf_relativeHlawka320Band0BoxCap560001_22)))
      (.split 1 false
        (.split 2 false
          (.leaf leaf_relativeHlawka320Band0BoxCap560001_23)
          (.leaf leaf_relativeHlawka320Band0BoxCap560001_24))
        (.leaf leaf_relativeHlawka320Band0BoxCap560001_25)))
    (.leaf leaf_relativeHlawka320Band0BoxCap560001_26)

private def supportIndex_relativeHlawka320Band0BoxCap560001 {n : ℕ} (start : ℕ) (h : start+n≤175)
    (j : Fin n) : Fin 175 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band0BoxCap560001_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560001.support (supportIndex_relativeHlawka320Band0BoxCap560001 0 (by decide) j)).witness).Valid supportGridRelative2049d640n64 (2049/1409:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560001_through128 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560001.support (supportIndex_relativeHlawka320Band0BoxCap560001 64 (by decide) j)).witness).Valid supportGridRelative2049d640n64 (2049/1409:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560001_through175 : ∀ j : Fin 47, ((model_relativeHlawka320Band0BoxCap560001.support (supportIndex_relativeHlawka320Band0BoxCap560001 128 (by decide) j)).witness).Valid supportGridRelative2049d640n64 (2049/1409:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560001 : ∀ j, ((model_relativeHlawka320Band0BoxCap560001.support j).witness).Valid supportGridRelative2049d640n64 (2049/1409:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560001 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560001_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560001 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560001_through128 a
    rwa [hEq] at hValid
  by_cases ht175 : j.val<175
  · let a : Fin 47 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560001 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560001_through175 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band0BoxCap560001_0_valid : leaf_relativeHlawka320Band0BoxCap560001_0.Valid model_relativeHlawka320Band0BoxCap560001 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560001) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560001_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560001_1_valid : leaf_relativeHlawka320Band0BoxCap560001_1.Valid model_relativeHlawka320Band0BoxCap560001 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560001) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka320Band0BoxCap560001_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560001_2_valid : leaf_relativeHlawka320Band0BoxCap560001_2.Valid model_relativeHlawka320Band0BoxCap560001 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560001) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560001_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560001_3_valid : leaf_relativeHlawka320Band0BoxCap560001_3.Valid model_relativeHlawka320Band0BoxCap560001 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560001) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560001_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560001_4_valid : leaf_relativeHlawka320Band0BoxCap560001_4.Valid model_relativeHlawka320Band0BoxCap560001 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560001) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560001_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560001_5_valid : leaf_relativeHlawka320Band0BoxCap560001_5.Valid model_relativeHlawka320Band0BoxCap560001 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560001) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560001_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560001_6_valid : leaf_relativeHlawka320Band0BoxCap560001_6.Valid model_relativeHlawka320Band0BoxCap560001 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560001) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560001_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560001_7_valid : leaf_relativeHlawka320Band0BoxCap560001_7.Valid model_relativeHlawka320Band0BoxCap560001 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560001) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true true).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560001_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560001_8_valid : leaf_relativeHlawka320Band0BoxCap560001_8.Valid model_relativeHlawka320Band0BoxCap560001 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560001) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560001_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560001_9_valid : leaf_relativeHlawka320Band0BoxCap560001_9.Valid model_relativeHlawka320Band0BoxCap560001 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560001) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560001_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560001_10_valid : leaf_relativeHlawka320Band0BoxCap560001_10.Valid model_relativeHlawka320Band0BoxCap560001 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560001) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560001_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560001_11_valid : leaf_relativeHlawka320Band0BoxCap560001_11.Valid model_relativeHlawka320Band0BoxCap560001 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560001) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560001_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560001_12_valid : leaf_relativeHlawka320Band0BoxCap560001_12.Valid model_relativeHlawka320Band0BoxCap560001 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560001) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560001_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560001_13_valid : leaf_relativeHlawka320Band0BoxCap560001_13.Valid model_relativeHlawka320Band0BoxCap560001 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560001) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560001_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560001_14_valid : leaf_relativeHlawka320Band0BoxCap560001_14.Valid model_relativeHlawka320Band0BoxCap560001 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560001) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560001_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560001_15_valid : leaf_relativeHlawka320Band0BoxCap560001_15.Valid model_relativeHlawka320Band0BoxCap560001 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560001) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560001_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560001_16_valid : leaf_relativeHlawka320Band0BoxCap560001_16.Valid model_relativeHlawka320Band0BoxCap560001 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560001) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560001_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560001_17_valid : leaf_relativeHlawka320Band0BoxCap560001_17.Valid model_relativeHlawka320Band0BoxCap560001 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560001) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560001_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560001_18_valid : leaf_relativeHlawka320Band0BoxCap560001_18.Valid model_relativeHlawka320Band0BoxCap560001 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560001) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560001_18 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560001_19_valid : leaf_relativeHlawka320Band0BoxCap560001_19.Valid model_relativeHlawka320Band0BoxCap560001 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560001) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560001_19 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560001_20_valid : leaf_relativeHlawka320Band0BoxCap560001_20.Valid model_relativeHlawka320Band0BoxCap560001 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560001) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560001_20 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560001_21_valid : leaf_relativeHlawka320Band0BoxCap560001_21.Valid model_relativeHlawka320Band0BoxCap560001 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560001) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560001_21 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560001_22_valid : leaf_relativeHlawka320Band0BoxCap560001_22.Valid model_relativeHlawka320Band0BoxCap560001 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560001) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560001_22 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560001_23_valid : leaf_relativeHlawka320Band0BoxCap560001_23.Valid model_relativeHlawka320Band0BoxCap560001 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560001) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560001_23 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560001_24_valid : leaf_relativeHlawka320Band0BoxCap560001_24.Valid model_relativeHlawka320Band0BoxCap560001 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560001) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560001_24 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560001_25_valid : leaf_relativeHlawka320Band0BoxCap560001_25.Valid model_relativeHlawka320Band0BoxCap560001 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560001) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560001_25 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560001_26_valid : leaf_relativeHlawka320Band0BoxCap560001_26.Valid model_relativeHlawka320Band0BoxCap560001 ((tailRatioRanges (1/4:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560001) (R:=(tailRatioRanges (1/4:ℚ)).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560001_26 (by decide +kernel)

private theorem valid_relativeHlawka320Band0BoxCap560001 : tree_relativeHlawka320Band0BoxCap560001.Valid model_relativeHlawka320Band0BoxCap560001 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560001_0_valid,⟨leaf_relativeHlawka320Band0BoxCap560001_1_valid,leaf_relativeHlawka320Band0BoxCap560001_2_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560001_3_valid,⟨leaf_relativeHlawka320Band0BoxCap560001_4_valid,leaf_relativeHlawka320Band0BoxCap560001_5_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560001_6_valid,⟨leaf_relativeHlawka320Band0BoxCap560001_7_valid,leaf_relativeHlawka320Band0BoxCap560001_8_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560001_9_valid,⟨leaf_relativeHlawka320Band0BoxCap560001_10_valid,leaf_relativeHlawka320Band0BoxCap560001_11_valid⟩⟩,⟨leaf_relativeHlawka320Band0BoxCap560001_12_valid,⟨leaf_relativeHlawka320Band0BoxCap560001_13_valid,leaf_relativeHlawka320Band0BoxCap560001_14_valid⟩⟩⟩⟩⟩⟩,leaf_relativeHlawka320Band0BoxCap560001_15_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560001_16_valid,leaf_relativeHlawka320Band0BoxCap560001_17_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560001_18_valid,leaf_relativeHlawka320Band0BoxCap560001_19_valid⟩,leaf_relativeHlawka320Band0BoxCap560001_20_valid⟩⟩,⟨leaf_relativeHlawka320Band0BoxCap560001_21_valid,leaf_relativeHlawka320Band0BoxCap560001_22_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560001_23_valid,leaf_relativeHlawka320Band0BoxCap560001_24_valid⟩,leaf_relativeHlawka320Band0BoxCap560001_25_valid⟩⟩,leaf_relativeHlawka320Band0BoxCap560001_26_valid⟩

theorem middlePrimal_replay_relativeHlawka320Band0BoxCap560001 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(2049/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0BoxCap560001.orders model_relativeHlawka320Band0BoxCap560001.signs := by
    simpa only [model_relativeHlawka320Band0BoxCap560001,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0BoxCap560001.orders model_relativeHlawka320Band0BoxCap560001.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0BoxCap560001.orders model_relativeHlawka320Band0BoxCap560001.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0BoxCap560001.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0BoxCap560000_1_valid
    · exact cap_relativeHlawka320Band0BoxCap560000_7_valid
    · exact cap_relativeHlawka320Band0BoxCap560000_2_valid
    · exact cap_relativeHlawka320Band0BoxCap560000_0_valid
    · exact cap_relativeHlawka320Band0BoxCap560000_6_valid
    · exact cap_relativeHlawka320Band0BoxCap560000_3_valid
    · exact cap_relativeHlawka320Band0BoxCap560000_5_valid
    · exact cap_relativeHlawka320Band0BoxCap560000_9_valid
    · exact cap_relativeHlawka320Band0BoxCap560000_8_valid
    · exact cap_relativeHlawka320Band0BoxCap560000_10_valid
    · exact cap_relativeHlawka320Band0BoxCap560000_13_valid
    · exact cap_relativeHlawka320Band0BoxCap560000_12_valid
    · exact cap_relativeHlawka320Band0BoxCap560000_11_valid
    · exact cap_relativeHlawka320Band0BoxCap560000_14_valid
  have hExtra : model_relativeHlawka320Band0BoxCap560001.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0BoxCap560001.extra.bound := by
    simp only [model_relativeHlawka320Band0BoxCap560001,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0BoxCap560001.signs i (model_relativeHlawka320Band0BoxCap560001.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0BoxCap560001 p (16/5 : ℝ) (2049/640:ℚ) (2049/1409:ℚ) supportGridRelative2049d640n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative2049d640n64,support_relativeHlawka320Band0BoxCap560001,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0BoxCap560001 valid_relativeHlawka320Band0BoxCap560001
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (16/5 : ℝ)≤p) (hb : p≤(2049/640 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,1,0]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320Band0BoxCap560000 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band0BoxCap560001 p ha hb X h he ht

#print axioms solution
