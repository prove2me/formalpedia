-- Prove2me | solution 1 for Hlawka320.b0r56p57
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T12:23:35.973894+00:00
-- url     : https://prove2.me/submissions/9aa71a26-2669-41db-9a00-e133722d7abe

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

def gridExponentsRelative103d32n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10113535518719, 10113535518722), (10227468408231, 10227468408234), (10341796986553, 10341796986556),
  (10456519591635, 10456519591638), (10571634580967, 10571634580970), (10687140331204, 10687140331207), (10803035237805, 10803035237808),
  (10919317714672, 10919317714675), (11035986193807, 11035986193810), (11153039124975, 11153039124978), (11270474975371, 11270474975374),
  (11388292229306, 11388292229309), (11506489387891, 11506489387894), (11625064968731, 11625064968734), (11744017505635, 11744017505638),
  (11863345548319, 11863345548322), (11983047662130, 11983047662133), (12103122427765, 12103122427768), (12223568441010, 12223568441013),
  (12344384312470, 12344384312473), (12465568667319, 12465568667322), (12587120145048, 12587120145051), (12709037399221, 12709037399224),
  (12831319097239, 12831319097242), (12953963920106, 12953963920109), (13076970562200, 13076970562203), (13200337731057, 13200337731060),
  (13324064147149, 13324064147152), (13448148543674, 13448148543677), (13572589666350, 13572589666353), (13697386273211, 13697386273214),
  (13822537134412, 13822537134415), (13948041032031, 13948041032034), (14073896759885, 14073896759888), (14200103123341, 14200103123344),
  (14326658939139, 14326658939142), (14453563035210, 14453563035213), (14580814250507, 14580814250510), (14708411434835, 14708411434838),
  (14836353448683, 14836353448686), (14964639163063, 14964639163066), (15093267459351, 15093267459354), (15222237229132, 15222237229135),
  (15351547374046, 15351547374049), (15481196805639, 15481196805642), (15611184445221, 15611184445224), (15741509223714, 15741509223717),
  (15872170081521, 15872170081524), (16003165968384, 16003165968387), (16134495843248, 16134495843251), (16266158674134, 16266158674137),
  (16398153438002, 16398153438005), (16530479120634, 16530479120637), (16663134716499, 16663134716502), (16796119228641, 16796119228644),
  (16929431668552, 16929431668555), (17063071056059, 17063071056062), (17197036419207, 17197036419210), (17331326794147, 17331326794150),
  (17465941225025, 17465941225028), (17600878763875, 17600878763878), (17736138470510, 17736138470513), (17871719412419, 17871719412422),
  (18007620664663, 18007620664666), (18143841309778, 18143841309781), (18280380437671, 18280380437674), (18417237145527, 18417237145530),
  (18554410537712, 18554410537715), (18691899725680, 18691899725683), (18829703827881, 18829703827884), (18967821969670, 18967821969673),
  (19106253283221, 19106253283224), (19244996907437, 19244996907440), (19384051987866, 19384051987869), (19523417676617, 19523417676620),
  (19663093132278, 19663093132281), (19803077519832, 19803077519835), (19943370010583, 19943370010586), (20083969782072, 20083969782075),
  (20224876018003, 20224876018006), (20366087908168, 20366087908171), (20507604648371, 20507604648374), (20649425440353, 20649425440356),
  (20791549491728, 20791549491731), (20933976015901, 20933976015904), (21076704232009, 21076704232012), (21219733364846, 21219733364849),
  (21363062644798, 21363062644801), (21506691307780, 21506691307783), (21650618595163, 21650618595166), (21794843753720, 21794843753723),
  (21939366035555, 21939366035558), (22084184698046, 22084184698049), (22229299003781, 22229299003784), (22374708220500, 22374708220503),
  (22520411621037, 22520411621040), (22666408483260, 22666408483263), (22812698090012, 22812698090015), (22959279729060, 22959279729063),
  (23106152693037, 23106152693040), (23253316279385, 23253316279388), (23400769790307, 23400769790310), (23548512532710, 23548512532713),
  (23696543818151, 23696543818154), (23844862962795, 23844862962798), (23993469287352, 23993469287355), (24142362117039, 24142362117042),
  (24291540781524, 24291540781527), (24441004614878, 24441004614881), (24590752955533, 24590752955536), (24740785146230, 24740785146233),
  (24891100533974, 24891100533977), (25041698469989, 25041698469992), (25192578309677, 25192578309680), (25343739412567, 25343739412570),
  (25495181142276, 25495181142279), (25646902866467, 25646902866470), (25798903956805, 25798903956808), (25951183788914, 25951183788917),
  (26103741742340, 26103741742343), (26256577200508, 26256577200511), (26409689550683, 26409689550686), (26563078183931, 26563078183934),
  (26716742495079, 26716742495082), (26870681882678, 26870681882681), (27024895748967, 27024895748970), (27179383499834, 27179383499837),
  (27334144544777, 27334144544780)
]

def supportGridRelative103d32n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative103d32n128[i.val]!⟩

theorem supportGridValidRelative103d32n128 : supportGridRelative103d32n128.Valid (103/71:ℚ) (103/71:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (2059/640 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2404215541607/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (333220007951/2000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12404215541607/10000000000000 : ℝ) ^ (2059/640 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12404215541607/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(2059/640:ℚ)) ⟨12404215541607, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (7035157790681/5000000000000 : ℝ) ^ (2059/640 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7035157790681/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(2059/640:ℚ)) ⟨7035157790681, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (2059/640 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(120351659/102950000:ℚ),(295489101/128687500:ℚ),(709413/1000000:ℚ),(2404215541607/10000000000000:ℚ),(333220007951/2000000000000:ℚ)⟩
private def cap_relativeHlawka320Band0BoxCap560570_0 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000001397/5000000000000:ℚ),(8311/12500000:ℚ),(154521/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560570_0_valid : cap_relativeHlawka320Band0BoxCap560570_0.Valid (2059/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560570_0) (p:=(2059/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(12433407923/10000000000000:ℚ)⟩,⟨(2611261/19531250000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2611261/19531250000:ℚ),(12433407923/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560570_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(5000000001397/5000000000000:ℚ),(154521/50000000:ℚ),(8311/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560570_1_valid : cap_relativeHlawka320Band0BoxCap560570_1.Valid (2059/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560570_1) (p:=(2059/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2611261/19531250000:ℚ)⟩,⟨(12433407923/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12433407923/10000000000000:ℚ),(2611261/19531250000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560570_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000001397/5000000000000:ℚ),(154521/50000000:ℚ),(154521/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560570_2_valid : cap_relativeHlawka320Band0BoxCap560570_2.Valid (2059/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560570_2) (p:=(2059/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(12433407923/10000000000000:ℚ)⟩,⟨(12433407923/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12433407923/10000000000000:ℚ),(12433407923/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560570_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4998484038897/5000000000000:ℚ),(154507/50000000:ℚ),(137899/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560570_3_valid : cap_relativeHlawka320Band0BoxCap560570_3.Valid (2059/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560570_3) (p:=(2059/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(2611261/19531250000:ℚ)⟩,⟨(1/10000000000000:ℚ),(12433407923/10000000000000:ℚ)⟩,⟨(12433407923/10000000000000:ℚ),(2611261/19531250000:ℚ)⟩,⟨(12433407923/10000000000000:ℚ),(12433407923/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560570_4 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4998484038897/5000000000000:ℚ),(137899/25000000:ℚ),(154507/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560570_4_valid : cap_relativeHlawka320Band0BoxCap560570_4.Valid (2059/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560570_4) (p:=(2059/640:ℚ)) (caps:=![⟨(2611261/19531250000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2611261/19531250000:ℚ),(12433407923/10000000000000:ℚ)⟩,⟨(12433407923/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12433407923/10000000000000:ℚ),(12433407923/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560570_5 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(4998484038897/5000000000000:ℚ),(137899/25000000:ℚ),(33241/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560570_5_valid : cap_relativeHlawka320Band0BoxCap560570_5.Valid (2059/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560570_5) (p:=(2059/640:ℚ)) (caps:=![⟨(2611261/19531250000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2611261/19531250000:ℚ),(2611261/19531250000:ℚ)⟩,⟨(12433407923/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12433407923/10000000000000:ℚ),(2611261/19531250000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560570_6 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(312310523057/312500000000:ℚ),(275773/50000000:ℚ),(275773/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560570_6_valid : cap_relativeHlawka320Band0BoxCap560570_6.Valid (2059/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560570_6) (p:=(2059/640:ℚ)) (caps:=![⟨(2611261/19531250000:ℚ),(2611261/19531250000:ℚ)⟩,⟨(2611261/19531250000:ℚ),(12433407923/10000000000000:ℚ)⟩,⟨(12433407923/10000000000000:ℚ),(2611261/19531250000:ℚ)⟩,⟨(12433407923/10000000000000:ℚ),(12433407923/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560570_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2492981967717/2500000000000:ℚ),(2554813/100000000:ℚ),(154389/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560570_7_valid : cap_relativeHlawka320Band0BoxCap560570_7.Valid (2059/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560570_7) (p:=(2059/640:ℚ)) (caps:=![⟨(12433407923/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12433407923/10000000000000:ℚ),(12433407923/10000000000000:ℚ)⟩,⟨(14453403749/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14453403749/1250000000000:ℚ),(12433407923/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560570_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000001397/5000000000000:ℚ),(178991/12500000:ℚ),(154521/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560570_8_valid : cap_relativeHlawka320Band0BoxCap560570_8.Valid (2059/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560570_8) (p:=(2059/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(12433407923/10000000000000:ℚ)⟩,⟨(14453403749/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14453403749/1250000000000:ℚ),(12433407923/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560570_9 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2492981967717/2500000000000:ℚ),(154389/50000000:ℚ),(2554813/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560570_9_valid : cap_relativeHlawka320Band0BoxCap560570_9.Valid (2059/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560570_9) (p:=(2059/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(12433407923/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(14453403749/1250000000000:ℚ)⟩,⟨(12433407923/10000000000000:ℚ),(12433407923/10000000000000:ℚ)⟩,⟨(12433407923/10000000000000:ℚ),(14453403749/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560570_10 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000001397/5000000000000:ℚ),(154521/50000000:ℚ),(178991/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560570_10_valid : cap_relativeHlawka320Band0BoxCap560570_10.Valid (2059/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560570_10) (p:=(2059/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(14453403749/1250000000000:ℚ)⟩,⟨(12433407923/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12433407923/10000000000000:ℚ),(14453403749/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560570_11 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2492981967717/2500000000000:ℚ),(2554813/100000000:ℚ),(1430709/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560570_11_valid : cap_relativeHlawka320Band0BoxCap560570_11.Valid (2059/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560570_11) (p:=(2059/640:ℚ)) (caps:=![⟨(12433407923/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12433407923/10000000000000:ℚ),(14453403749/1250000000000:ℚ)⟩,⟨(14453403749/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14453403749/1250000000000:ℚ),(14453403749/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560570_12 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2492981967717/2500000000000:ℚ),(1430709/100000000:ℚ),(2554813/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560570_12_valid : cap_relativeHlawka320Band0BoxCap560570_12.Valid (2059/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560570_12) (p:=(2059/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(12433407923/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(14453403749/1250000000000:ℚ)⟩,⟨(14453403749/1250000000000:ℚ),(12433407923/10000000000000:ℚ)⟩,⟨(14453403749/1250000000000:ℚ),(14453403749/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560570_13 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(178991/12500000:ℚ),(178991/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560570_13_valid : cap_relativeHlawka320Band0BoxCap560570_13.Valid (2059/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560570_13) (p:=(2059/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(14453403749/1250000000000:ℚ)⟩,⟨(14453403749/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14453403749/1250000000000:ℚ),(14453403749/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band0BoxCap560570 : ChartReplay 128 98 14 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative103d32n128 (by decide) (103/71:ℚ) 68301280805319375730680043666754886853179450401007372127877120829781987717930779380870610973697114864305556472481083253587334724095568700161144230122596404118634560416123546193882360347569895750096633969656329241614168940241569480986074103596684323543290892023038996811959117110823435859807343309295086355588976951029743410094919189583464934146745967652477318182261915844491297645485418483688845045105064193730801417779387764812866268956355438599244371910064525264495498536585627473874041633856456587486190597390648343658299864983216066562624568529648544906957676187740946065929226268234768721368085406419193232396018652980665370077868359408264046198412052060981210503288014680698240170694560147641877397437896632995585085997650471178051935965555737829761244170731587145117815330645501512240641160750989313341892593364806285249739541310936637622777504854751591055227099866643832957211788544478144140234957673408331998856260222882073942129931830806613925015561480200847332119771360549076613535708761466844364535021878212019080002622097919844704994785476012189293257170150793314047228417236606177060215075568176679728503139791612644734735421944124440535113161752957193406746088808456314696412934806069668705574441957305182657215650336662183624252354690279997503200366286768204981709430868180127368039046360767839314176311816357740842307698529586913097422817941806229363379063027949815700255170332430526008412351438544324827362328637095857982136145484539338231136124090957667148739781071384531296215486324231714598356970024159205835839563833382384220512926992433355874434884612282388951020857295289893259643620448263389305990300073725938202100290281363962915419111166910502195581055638686725112766294102141248697586510470390849183239371013347708575376962915081745884889334193727859697189287937662931013822892229878980718701597564723700496079413244714698645597340253904407469655423374056705671127948434233832927595061206736929405195968377839560744429576542829582617175042826916830009139216646673603638337291799194562378881339911486570164216695119301272772827542260245462206290614507882437067186926285409534173709263613868649947757169055384932502224601661653224785341391303437005824690936269270211082791555551558556882586592487738592602807911926578379335225902479213371290164565448851437469357516615326205797299419669790364246340203890579853842451553839098489636145961775559205669803573658271318507766507835570623877328466044996610978933901654490966380540636531717377500845643952349719571253606628383500162116236326981427335395843236840494661 j.val
  caps := ![cap_relativeHlawka320Band0BoxCap560570_0,cap_relativeHlawka320Band0BoxCap560570_1,cap_relativeHlawka320Band0BoxCap560570_2,cap_relativeHlawka320Band0BoxCap560570_3,cap_relativeHlawka320Band0BoxCap560570_4,cap_relativeHlawka320Band0BoxCap560570_5,cap_relativeHlawka320Band0BoxCap560570_6,cap_relativeHlawka320Band0BoxCap560570_7,cap_relativeHlawka320Band0BoxCap560570_8,cap_relativeHlawka320Band0BoxCap560570_9,cap_relativeHlawka320Band0BoxCap560570_10,cap_relativeHlawka320Band0BoxCap560570_11,cap_relativeHlawka320Band0BoxCap560570_12,cap_relativeHlawka320Band0BoxCap560570_13]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0BoxCap560570_0 : ReplayLeaf 98 14 := (decodeReplayLeaf 16 3485047199099326876774828029296429259073971276654117577914969349418679432784432162226815728103493479456779462070473316397682580256368553662162582877267216454695730968326131616802902371231109237091624822902784018687519645000355517037470795174371457 (-82647497427449708763/20590000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560570_1 : ReplayLeaf 98 14 := (decodeReplayLeaf 16 3485087076951267002398963274858017303085725393288409796724833203822084754293269440685413439719544738693947668451144224363950182807062066865868318337815345501581998540885842807727616148291795258620976467176055193943039122041293329569608043170939009 (-82648443898250334321/20590000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560570_2 : ReplayLeaf 98 14 := (decodeReplayLeaf 16 3485139118720161380723883723215507932239881534021776274712415010238922123586662929698408182409892215151016849266368140162699239037353097265647090025013251718504542839351630627753166380440345928429736622861857399522653962522203088483596013366853892 (-103312096927458155583369/25737500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560570_3 : ReplayLeaf 98 14 := (decodeReplayLeaf 16 3484926549713181241332675295703703569524791958619085124048908692122145620059050021109704464615294384435327881909684346733351793117526094517395601765754161582292140677535636881058779426246731505569430468565252333537207697467141402857177496743432323 (-12913224505452594151311/3217187500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560570_4 : ReplayLeaf 98 14 := (decodeReplayLeaf 16 3485135758666012858415058286328969567643880677660642585826553240999132123147536391168022917630996338768664500323867771048228951166026871012787428291315120539443022950047999694347446344585817632880222895815948905788949747111515506326847211985879302 (-103311997913156984402643/25737500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560570_5 : ReplayLeaf 98 14 := (decodeReplayLeaf 16 3484959759550689463978857565119144141992029842218013969350456174905508775002496057778385582557725980659306583193080023023991855297113326244165864943641203952465448666734117391900868776415023086322361349478979322959448393784851344496599453531492483 (-41322711827530567893/10295000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560570_6 : ReplayLeaf 98 14 := (decodeReplayLeaf 16 3485140629442181233734433792400412960533802762487047639676085352636842290580034100810811571481495504579040442503170238110955835138972803313560208350187295755484967190277787774479741146307570366216009293083258950611362925820395666885123391785189638 (-103312142214972376364619/25737500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560570_7 : ReplayLeaf 98 14 := (decodeReplayLeaf 16 3485028914153498799789979076199666890189819066719411586621666036930758955563850056101380496168447273637865027123747924418102054782867528860169038169383764651145226935573339170439447377079083114883463719529787319699781298762355478545943326379860099 (-103308831429042481912881/25737500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560570_8 : ReplayLeaf 98 14 := (decodeReplayLeaf 16 3485231923936662221901727258713698577513387738259022125735481930194979982578968015704481227538405200034501138705391007862723645713266943096476761310719336184186528768917651061666273957801755722797261074923718566511859174574607991531831851103994118 (-103314849476942782030869/25737500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560570_9 : ReplayLeaf 98 14 := (decodeReplayLeaf 16 3481493850673749056005229447599373040178200087336322570817239738884158509129879663200847693723346019466833568476352571122209506025358513428100026495762380898068014457547339777721647764569495671618299595144195594366470993572811514129003156618002690 (-16125631175016587662947/4021484375000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560570_10 : ReplayLeaf 98 14 := (decodeReplayLeaf 16 3481255000313008864746784738713419069217249084882235169313590370865128678830647130045349641663557785080502451680854857648373263502109839553068219430311716092438157116033660775344591767579050234113992845423053068720964379933499828786348162883698946 (-103196958232564828341399/25737500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560570_11 : ReplayLeaf 98 14 := (decodeReplayLeaf 16 3483843882963505119059013913310679722856897372189680337604556543509212080260979005152654415430814413201257922096049458844071348884785370021615476642017349606319456153670630968038017419749357050591692438461006943954273012520335325355821182459621506 (-103273703705455885839387/25737500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560570_12 : ReplayLeaf 98 14 := (decodeReplayLeaf 16 3484894642222243371637503346370042012042344379700119198890134981235093400162542696415503389063474360344356740085452705622492535790972868430146016873213812720601473787379276603538756613919345696770262591257954642039526286770441186853722728660648202 (-5165242564526088771/1286875000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560570_13 : ReplayLeaf 98 14 := (decodeReplayLeaf 16 3481752887406307516191364611437079020264123076780943462468042728994526531908261201964350445576106853854178219524811481962876564518844650723694107888937591661377840655767312415922233463928585390368459135634193078496398853183422760285524662470230282 (-206423435568320360023191/51475000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560570_14 : ReplayLeaf 98 14 := (decodeReplayLeaf 16 3484887114659074507931942949524154671213813567469769091898654477503840534941849339397698124147573184825429495907098323339853008104746456751536462663257153873392139860456310189052444861246030508488380212256495148276171306161814141492265270585192576 (-51652313317345004905509/12868750000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560570_15 : ReplayLeaf 98 14 := (decodeReplayLeaf 16 3478695133944067300268476023543092254570082507703488602320502783650560135468375845669494718310624598778031412449319600073560866672320443318635837037097586988743012016040528849904030172049609798112374112767662885098438029811183357065211399937273984 (-103121075728371457484619/25737500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560570_16 : ReplayLeaf 98 14 := (decodeReplayLeaf 16 3482305863759471665356742624813712066841046141068451546939598532445877989711023531892747241832460317311150956436433150454620957652309350278878957553035028173229406645575103729539510710039053880439622956841247873196289258783402275242952427497050240 (-82582488073039233063/20590000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560570_17 : ReplayLeaf 98 14 := (decodeReplayLeaf 16 3481849808037966753614227844723585346827368319914003042198841204878413203588245090700443135383004390552721507960050504096754559214246489295708050216236508290166742145636136462369386475195262774702845418735215730842398069426573634618005977558364288 (-12901823810613417739971/3217187500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560570_18 : ReplayLeaf 98 14 := (decodeReplayLeaf 16 3483720368414908565481915805088859631261648512245804507628312957688418937876147368138286576335883501587955941839487857817487088016257077161665517267785611319263193745095046208736674541741302443695461336818963726749624836778037291145901907408978048 (-206540083663974953942727/51475000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band0BoxCap560570 : ChartTree 98 14 :=
  .split 0 false
    (.split 1 true
      (.split 2 false
        (.split 0 true
          (.split 2 true
            (.split 1 false
              (.split 0 false
                (.split 1 true
                  (.leaf leaf_relativeHlawka320Band0BoxCap560570_0)
                  (.leaf leaf_relativeHlawka320Band0BoxCap560570_1))
                (.split 1 false
                  (.split 2 false
                    (.leaf leaf_relativeHlawka320Band0BoxCap560570_2)
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560570_3)
                      (.leaf leaf_relativeHlawka320Band0BoxCap560570_4)))
                  (.split 2 false
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560570_5)
                      (.leaf leaf_relativeHlawka320Band0BoxCap560570_6))
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560570_7)
                      (.leaf leaf_relativeHlawka320Band0BoxCap560570_8)))))
              (.leaf leaf_relativeHlawka320Band0BoxCap560570_9))
            (.leaf leaf_relativeHlawka320Band0BoxCap560570_10))
          (.leaf leaf_relativeHlawka320Band0BoxCap560570_11))
        (.leaf leaf_relativeHlawka320Band0BoxCap560570_12))
      (.leaf leaf_relativeHlawka320Band0BoxCap560570_13))
    (.split 1 true
      (.split 2 false
        (.split 1 false
          (.split 2 true
            (.leaf leaf_relativeHlawka320Band0BoxCap560570_14)
            (.leaf leaf_relativeHlawka320Band0BoxCap560570_15))
          (.leaf leaf_relativeHlawka320Band0BoxCap560570_16))
        (.leaf leaf_relativeHlawka320Band0BoxCap560570_17))
      (.leaf leaf_relativeHlawka320Band0BoxCap560570_18))

private def supportIndex_relativeHlawka320Band0BoxCap560570 {n : ℕ} (start : ℕ) (h : start+n≤98)
    (j : Fin n) : Fin 98 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band0BoxCap560570_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560570.support (supportIndex_relativeHlawka320Band0BoxCap560570 0 (by decide) j)).witness).Valid supportGridRelative103d32n128 (103/71:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560570_through98 : ∀ j : Fin 34, ((model_relativeHlawka320Band0BoxCap560570.support (supportIndex_relativeHlawka320Band0BoxCap560570 64 (by decide) j)).witness).Valid supportGridRelative103d32n128 (103/71:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560570 : ∀ j, ((model_relativeHlawka320Band0BoxCap560570.support j).witness).Valid supportGridRelative103d32n128 (103/71:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560570 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560570_through64 a
    rwa [hEq] at hValid
  by_cases ht98 : j.val<98
  · let a : Fin 34 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560570 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560570_through98 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band0BoxCap560570_0_valid : leaf_relativeHlawka320Band0BoxCap560570_0.Valid model_relativeHlawka320Band0BoxCap560570 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560570) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560570_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560570_1_valid : leaf_relativeHlawka320Band0BoxCap560570_1.Valid model_relativeHlawka320Band0BoxCap560570 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560570) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560570_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560570_2_valid : leaf_relativeHlawka320Band0BoxCap560570_2.Valid model_relativeHlawka320Band0BoxCap560570 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560570) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560570_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560570_3_valid : leaf_relativeHlawka320Band0BoxCap560570_3.Valid model_relativeHlawka320Band0BoxCap560570 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560570) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560570_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560570_4_valid : leaf_relativeHlawka320Band0BoxCap560570_4.Valid model_relativeHlawka320Band0BoxCap560570 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560570) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560570_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560570_5_valid : leaf_relativeHlawka320Band0BoxCap560570_5.Valid model_relativeHlawka320Band0BoxCap560570 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560570) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560570_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560570_6_valid : leaf_relativeHlawka320Band0BoxCap560570_6.Valid model_relativeHlawka320Band0BoxCap560570 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560570) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560570_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560570_7_valid : leaf_relativeHlawka320Band0BoxCap560570_7.Valid model_relativeHlawka320Band0BoxCap560570 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560570) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560570_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560570_8_valid : leaf_relativeHlawka320Band0BoxCap560570_8.Valid model_relativeHlawka320Band0BoxCap560570 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560570) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560570_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560570_9_valid : leaf_relativeHlawka320Band0BoxCap560570_9.Valid model_relativeHlawka320Band0BoxCap560570 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560570) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560570_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560570_10_valid : leaf_relativeHlawka320Band0BoxCap560570_10.Valid model_relativeHlawka320Band0BoxCap560570 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560570) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560570_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560570_11_valid : leaf_relativeHlawka320Band0BoxCap560570_11.Valid model_relativeHlawka320Band0BoxCap560570 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560570) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560570_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560570_12_valid : leaf_relativeHlawka320Band0BoxCap560570_12.Valid model_relativeHlawka320Band0BoxCap560570 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560570) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560570_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560570_13_valid : leaf_relativeHlawka320Band0BoxCap560570_13.Valid model_relativeHlawka320Band0BoxCap560570 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560570) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560570_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560570_14_valid : leaf_relativeHlawka320Band0BoxCap560570_14.Valid model_relativeHlawka320Band0BoxCap560570 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560570) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560570_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560570_15_valid : leaf_relativeHlawka320Band0BoxCap560570_15.Valid model_relativeHlawka320Band0BoxCap560570 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560570) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560570_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560570_16_valid : leaf_relativeHlawka320Band0BoxCap560570_16.Valid model_relativeHlawka320Band0BoxCap560570 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560570) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560570_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560570_17_valid : leaf_relativeHlawka320Band0BoxCap560570_17.Valid model_relativeHlawka320Band0BoxCap560570 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560570) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560570_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560570_18_valid : leaf_relativeHlawka320Band0BoxCap560570_18.Valid model_relativeHlawka320Band0BoxCap560570 (((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560570) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560570_18 (by decide +kernel)

private theorem valid_relativeHlawka320Band0BoxCap560570 : tree_relativeHlawka320Band0BoxCap560570.Valid model_relativeHlawka320Band0BoxCap560570 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560570_0_valid,leaf_relativeHlawka320Band0BoxCap560570_1_valid⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560570_2_valid,⟨leaf_relativeHlawka320Band0BoxCap560570_3_valid,leaf_relativeHlawka320Band0BoxCap560570_4_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560570_5_valid,leaf_relativeHlawka320Band0BoxCap560570_6_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560570_7_valid,leaf_relativeHlawka320Band0BoxCap560570_8_valid⟩⟩⟩⟩,leaf_relativeHlawka320Band0BoxCap560570_9_valid⟩,leaf_relativeHlawka320Band0BoxCap560570_10_valid⟩,leaf_relativeHlawka320Band0BoxCap560570_11_valid⟩,leaf_relativeHlawka320Band0BoxCap560570_12_valid⟩,leaf_relativeHlawka320Band0BoxCap560570_13_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560570_14_valid,leaf_relativeHlawka320Band0BoxCap560570_15_valid⟩,leaf_relativeHlawka320Band0BoxCap560570_16_valid⟩,leaf_relativeHlawka320Band0BoxCap560570_17_valid⟩,leaf_relativeHlawka320Band0BoxCap560570_18_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band0BoxCap560570 (p : ℝ) (hpa : (2059/640 : ℝ)≤p) (hpb : p≤(103/32 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (120351659/102950000 : ℝ) (295489101/128687500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0BoxCap560570.orders model_relativeHlawka320Band0BoxCap560570.signs := by
    simpa only [model_relativeHlawka320Band0BoxCap560570,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0BoxCap560570.orders model_relativeHlawka320Band0BoxCap560570.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0BoxCap560570.orders model_relativeHlawka320Band0BoxCap560570.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0BoxCap560570.caps j).Valid (2059/640 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0BoxCap560570_0_valid
    · exact cap_relativeHlawka320Band0BoxCap560570_1_valid
    · exact cap_relativeHlawka320Band0BoxCap560570_2_valid
    · exact cap_relativeHlawka320Band0BoxCap560570_3_valid
    · exact cap_relativeHlawka320Band0BoxCap560570_4_valid
    · exact cap_relativeHlawka320Band0BoxCap560570_5_valid
    · exact cap_relativeHlawka320Band0BoxCap560570_6_valid
    · exact cap_relativeHlawka320Band0BoxCap560570_7_valid
    · exact cap_relativeHlawka320Band0BoxCap560570_8_valid
    · exact cap_relativeHlawka320Band0BoxCap560570_9_valid
    · exact cap_relativeHlawka320Band0BoxCap560570_10_valid
    · exact cap_relativeHlawka320Band0BoxCap560570_11_valid
    · exact cap_relativeHlawka320Band0BoxCap560570_12_valid
    · exact cap_relativeHlawka320Band0BoxCap560570_13_valid
  have hExtra : model_relativeHlawka320Band0BoxCap560570.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0BoxCap560570.extra.bound := by
    simp only [model_relativeHlawka320Band0BoxCap560570,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0BoxCap560570.signs i (model_relativeHlawka320Band0BoxCap560570.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0BoxCap560570 p (2059/640 : ℝ) (103/32:ℚ) (103/71:ℚ) supportGridRelative103d32n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative103d32n128,support_relativeHlawka320Band0BoxCap560570,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0BoxCap560570 valid_relativeHlawka320Band0BoxCap560570
private def model_relativeHlawka320Band0BoxCap560571 : ChartReplay 128 180 11 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative103d32n128 (by decide) (103/71:ℚ) 4858865498069119148470329747729199668966911848424341685709994514232636154435881301064672957657719163810148377641021654444391323311416622737946619578013188571385293392765951569719648131291994232523763410712668106032949466733979097118056679733021210798388323404046767391223120711007316515118011525502856759015942531005992741095473307685183229606810632043446601438340747298024581689984793680508475992945994566303509212178523322933146725560423647593845291266561036426471962871834522653208086209536827388939126793351999556088384371301203732273497531773814053885529111062007666171544885868841352985471898275121519728846564566877965124438005374871589458854500861572293358982555267634526369998811439208766106931662694404599420121510687514035461622734221382243447761070584062086123784040249725189981289863767163068107106837478289007960338376399167238309912057080174561106287949986026447033617096579411727537624177169559322712510143415467380556412410858957835695529140855673346714651583859366642488215323220005744503754756138871125860932113501919112181372647951002928074473899664394171015774124875691934888108135810092119339181195648907111748261267873630327995267925873278592257276258717612654190447276890323871620844182771721661181567645238276129444135829030446174487124519450369037595818623951124250472195056556823870314086303960646972539685052951088984112530908473049105558150370898781684594074999127467330759119503616561441371443964513113308808664420063436651714675902686680763776674242634891346326166164966265749989854745059046683463994490690482829478919092007301550651802840043897240142976924075412296081639660048785764118908432041604611815231605277042301836501264523714886057368129581567540013244174516081189444757927836321708845673482340950827298372619296018538741252595404565208099483188887974091436247666648424626840324130350645276727590384836210790076950442870595000947568588524036078873601417481200904758409690258126086236378283015602181871027873553940437196181892607369350429696472239964401197030682582045617110399855779409768949378339386402027656410071376877753608661425411919694104237530733801207510512897730616940332502761561257671129096009742069294531777313732218570064984880522643182281048990840156688212499392507926068273324198412116692150472787224357992266969768956947584943438355269570431051434224725595448849951153674134741770300429622184065881956788276533758250840461975780201031099647708825169934856959601446160192836613176759299961204308122987361928863667465791426318415593339430415190075042349739879097467186756420342934148995420611847137666200262359177136846776275122917080220720994239609054959731137337175295229932184892382676893277007660585460604045594671453156950195069736163870130944476068213863584007668469303717123960518516499203152851801262270298987016674095463307739681960048911614532931346137817613874980959997401297253385059701852657531912138390163700063912626564947672314866754280636568945830040062383991095794220848273525398200817995461509163772470667661060818351599947020864405992455032280910263375946767003191609953389709734639598790279355652006968325224408071758189489413869355748469267726085068248385156509038319218926851523483613693711191016298943535093130223272840831966195614949059230412181306279365135915453626242723842415848073741275108718892285118407984472160289848356345445186545041579017540351469398649695536472052795109419072196299175370211697648832590928078684577696974272905708190935837461926340114569301627281426361186217832749606167740626482117941735592508335320713404354145345937929555119109045381281731104629675694689094065259683896452168806939449615092984384072328912276418986978419953671572734981451991634809529456149692976655556257084440745958953521034762545793882620615409742282916778624629345598920043232448488662203739141327761109038036145918113457193258567548923205026231793596514963066351016352012768080814716429608577158492568029109470931074502358775823113990307759970237172928194642929776559033701808389474271623987783044956136946700863013495342561967350091909648100031966495225371833798749827506294275535745799091440086563387434156859082599772230075025634827750263279700205478105945598835694355634790562322955505255703267252679932533202259469166172202392463605969750003085053687692588870932569980989147435688236864309286801106605692960124409779879064689008380436808657278559643019831812632918961782361170953373500465814676128189652059129638145457728969638919166754443193712318141196718077207915586071635953754001011532824627072467006297625568374199969541604022266092723730062299893975692805651545369652245490479182479527885251976325727133307037983789839632651833756722181182086849611644126343015522498 j.val
  caps := ![cap_relativeHlawka320Band0BoxCap560570_0,cap_relativeHlawka320Band0BoxCap560570_2,cap_relativeHlawka320Band0BoxCap560570_4,cap_relativeHlawka320Band0BoxCap560570_5,cap_relativeHlawka320Band0BoxCap560570_6,cap_relativeHlawka320Band0BoxCap560570_9,cap_relativeHlawka320Band0BoxCap560570_7,cap_relativeHlawka320Band0BoxCap560570_8,cap_relativeHlawka320Band0BoxCap560570_11,cap_relativeHlawka320Band0BoxCap560570_13,cap_relativeHlawka320Band0BoxCap560570_12]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0BoxCap560571_0 : ReplayLeaf 180 11 := (decodeReplayLeaf 16 3485081268485569286573323158487644009891992337435526353395062802796032148110789590117393318335144002042778599628544514306714628535372799322810228087863087398817893744970904327045124764416357299493308397146636702748313367901203309529020238895984769 (-3228449443231979291109/804296875000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560571_1 : ReplayLeaf 180 11 := (decodeReplayLeaf 16 3485068870146233415370997113729766260325230885676392557945986080885131913225221004068709058856574557893107543995202778843562141898072244755334677627894387679695380619304850437941660299121797295876611238847813232278815572814811510110654821604290689 (-103310016677335290304131/25737500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560571_2 : ReplayLeaf 180 11 := (decodeReplayLeaf 16 3485142947619073457024184298438267133022215399930222621668752708040997602658071317724193059024753094058197410520408893500289138213669498176518559537511265391625962975908980903190094230993733698917131637399445163623329759414940972790152378502783105 (-103312210394787895777881/25737500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560571_3 : ReplayLeaf 180 11 := (decodeReplayLeaf 16 3485140368972867545696837737763898335658131965020987296940795247248436864539495959586227757491371439815127881286664265664901683639187179287899428066387305822054105187700942594791266978742758101143376437045849606398718796768485000082990454087794946 (-103312133135181788905869/25737500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560571_4 : ReplayLeaf 180 11 := (decodeReplayLeaf 16 3484966062908082331183047430010502643656243791669660019909853453865265400527348097600774275395872198942001480820534598931530933699405111478084253273303126352490619278085303760432605784282457648878169212476036421524180306352242553903025433398710403 (-51653482957968242568369/12868750000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560571_5 : ReplayLeaf 180 11 := (decodeReplayLeaf 16 3485141983882612446610244688193570004179859819242759535776158922325803152834499865711458220820157191408919071667819958558542647397648182484452360963763114100570731915218188948764740450070351302649938537952159971223569798472874218588822967868113156 (-103312183204532089604619/25737500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560571_6 : ReplayLeaf 180 11 := (decodeReplayLeaf 16 3485090280723826049705112183188784651070867213738102983827507563605852614216637336277126678405088659911154264113453109863987746732744238616693558920861833497538449820295215458207097693973298334544831787597112079830114930878303309348317619985309827 (-103310650259642925311631/25737500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560571_7 : ReplayLeaf 180 11 := (decodeReplayLeaf 16 3485223067979993994677048159649517595819479369585980005857519485184199317894485120961433650075947754195880250030328841032054020950894461387160494263424534747026991415256545579995607682645943294599761562089942122283849353819507009079013639190921476 (-51657293173805644645887/12868750000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560571_8 : ReplayLeaf 180 11 := (decodeReplayLeaf 16 3484923710597661034023738590390497657377892218082846827647496590112455590564095767560900253194407901185387714855132188393191740797481509138291206114346981201074787831379978350743065596107421685806102571896505799621511885382934056146991915306930307 (-103305714962180204447607/25737500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560571_9 : ReplayLeaf 180 11 := (decodeReplayLeaf 16 3485059962095701946858994331588330454332561744964075483825611881293109623297262922895849935644482538698450007488131360836255424666279499179260175749600089120682185090117675304507001286038489553043809400352538524913807160195046611973602968681316483 (-20661950354297660653431/5147500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560571_10 : ReplayLeaf 180 11 := (decodeReplayLeaf 16 3484946762131931214513325176117193655319820917865758399299277595403760323035817194231187950848420217031385966508984113916926259805850038591478540815135386081869779696353434443829581371788948302435208451208283929457678687503785699465249059011141763 (-51653198683172073371613/12868750000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560571_11 : ReplayLeaf 180 11 := (decodeReplayLeaf 16 3485051001951307525575840917292411431186358703340445270545310754594652642461457203405041571159307173489731573872798425408928279848985176355690566554608346383556031885354240529371096862138760669806299126246684720634707191670807057762986986710679812 (-103309488140171602649619/25737500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560571_12 : ReplayLeaf 180 11 := (decodeReplayLeaf 16 3485147349550476645717086972032481318043112657489546462224844984396718176751499955748447102810775453565964614867438553717791719712436358320137414087433682725056189273219845340725295688447698382158247491500970419419311347645388828250016925996204292 (-41324936272344220041/10295000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560571_13 : ReplayLeaf 180 11 := (decodeReplayLeaf 16 3485085227619138838255510321763760997743715072928704009598702190165527466350070312341847612759379784487354556208858781333087836908620257694633989142592913851442974423148281407036885147167407304702879675013302537349545515289772075136051835247706372 (-25827624808625780413881/6434375000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560571_14 : ReplayLeaf 180 11 := (decodeReplayLeaf 16 3480282616270788425850534054682752243461726358292694824317161666879762311992751612930567742195708160328328265141717465028531814260357263091451522037587948361229996987124888418288961352298198858534558556416717647934152995536561055760478818730950913 (-103168132092030718820637/25737500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560571_15 : ReplayLeaf 180 11 := (decodeReplayLeaf 16 3484330309406997647129844518427535755952200741262543547713359952529992729772062324866465772456168556202739262177488807886571577618463050502932788981936190147027388708409075879109589258434792126442693617705639812822092489795547936636574298450346241 (-12911014983210726133689/3217187500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560571_16 : ReplayLeaf 180 11 := (decodeReplayLeaf 16 3479741178708224718253785779477265744186031832765124558122575540293317555021322163577424379409546008015781365105397615150043711860450435300203301976062962233748912398528630749899466453768854747565293189145577406304812299072376741147573228335972609 (-103152082906987731485637/25737500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560571_17 : ReplayLeaf 180 11 := (decodeReplayLeaf 16 3484596873702724770830029223936991421089081778251673376025463365357494482142944550416868155633897224269192103842096752927220934586914785326659218388840743781387586666397559975235446138408679267970555808434375646186070182454957060047610282792870016 (-51648010958414315794131/12868750000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560571_18 : ReplayLeaf 180 11 := (decodeReplayLeaf 16 3483361702169828107278647794265839447983798161729965211662288867140779397806352684888231656895838309749947010310453577839841815694367753212300091925806443584591740438521026338393238225660748176651320443719995972642831372231054277903651468640243840 (-82607526250777854147/20590000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560571_19 : ReplayLeaf 180 11 := (decodeReplayLeaf 16 3481875724734687806543337401266207078051503991135399104835571095698214601659172453528133099979789487296360658117853716623327077250678261934914878269978636547009010170923231772037646570097120756659633646387773688225535792010284596368399200686620934 (-103215357921743488490637/25737500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560571_20 : ReplayLeaf 180 11 := (decodeReplayLeaf 16 3484580932980721012983808077704411205114677233497803819918138554563394667261806644665730775844858781916106748585760555684366042714609609138525579594007207988296036440477064612016476617866104344660804506506564556718499832041086328413182591368610049 (-6455971938504764530923/1608593750000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560571_21 : ReplayLeaf 180 11 := (decodeReplayLeaf 16 3484430668233599097555675505049132605274317190023973866072859540097282214280107449647125065670805943912490733004221077843474149705196359098204745553196302727257658312438181911343681911934069440335722183200381126208518990214860893580342429617668358 (-20658220017495619944081/5147500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560571_22 : ReplayLeaf 180 11 := (decodeReplayLeaf 16 3483317448433415719959393990625449959607381773380550194201748645474688722471005048062635226938520111269993256560630265756208182267612053660399497914873683223121169858381139971132161214735905864814142866138132530489346536177719624024459893052719367 (-206516193051687235006809/51475000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560571_23 : ReplayLeaf 180 11 := (decodeReplayLeaf 16 3484489169641474702936458021477192148298068611501119888536720377193339073228227102398952211477987028991879126102671655846329395046902460920311577651683342621211280856962928969492612002228608501452746003097063357463550266926631615751562084638359682 (-12911603658577567500657/3217187500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560571_24 : ReplayLeaf 180 11 := (decodeReplayLeaf 16 3483415879787094839286459678278083619182639599257556776987356305383167550640775055630853395997860243225869186558338115914069863291452508321748540383392616177697810902430902915069337867336920773662197485536148309288424579885420485970334705518395522 (-103261013915002225539387/25737500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560571_25 : ReplayLeaf 180 11 := (decodeReplayLeaf 16 3482106005655004961512682054563145909144733363731906255178008048813862215022045097727374339801403412031334269678519076078578739071431978951546819332198822502703601962312337576147333817116738319366760469149744404359857888207104175830243375373930626 (-103222185632707144673601/25737500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560571_26 : ReplayLeaf 180 11 := (decodeReplayLeaf 16 3480433740566646222155573598597396159671104985980460583814788560206075843568413811731033549539243633444119039812261324228258974936394039827376493799622548866545491339449006865769604564381005766561743090430480474154704501652562042767777911337926786 (-206345225397097211462727/51475000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band0BoxCap560571 : ChartTree 180 11 :=
  .split 0 true
    (.split 2 true
      (.split 1 false
        (.split 0 false
          (.split 2 false
            (.split 1 true
              (.split 0 false
                (.split 2 false
                  (.leaf leaf_relativeHlawka320Band0BoxCap560571_0)
                  (.split 1 false
                    (.leaf leaf_relativeHlawka320Band0BoxCap560571_1)
                    (.leaf leaf_relativeHlawka320Band0BoxCap560571_2)))
                (.split 2 false
                  (.split 1 false
                    (.leaf leaf_relativeHlawka320Band0BoxCap560571_3)
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560571_4)
                      (.leaf leaf_relativeHlawka320Band0BoxCap560571_5)))
                  (.split 1 false
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560571_6)
                      (.leaf leaf_relativeHlawka320Band0BoxCap560571_7))
                    (.split 0 true
                      (.split 1 true
                        (.leaf leaf_relativeHlawka320Band0BoxCap560571_8)
                        (.split 2 true
                          (.leaf leaf_relativeHlawka320Band0BoxCap560571_9)
                          (.leaf leaf_relativeHlawka320Band0BoxCap560571_10)))
                      (.split 1 true
                        (.leaf leaf_relativeHlawka320Band0BoxCap560571_11)
                        (.split 2 true
                          (.leaf leaf_relativeHlawka320Band0BoxCap560571_12)
                          (.leaf leaf_relativeHlawka320Band0BoxCap560571_13)))))))
              (.leaf leaf_relativeHlawka320Band0BoxCap560571_14))
            (.split 1 true
              (.leaf leaf_relativeHlawka320Band0BoxCap560571_15)
              (.leaf leaf_relativeHlawka320Band0BoxCap560571_16)))
          (.split 1 true
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band0BoxCap560571_17)
              (.leaf leaf_relativeHlawka320Band0BoxCap560571_18))
            (.leaf leaf_relativeHlawka320Band0BoxCap560571_19)))
        (.split 0 false
          (.leaf leaf_relativeHlawka320Band0BoxCap560571_20)
          (.leaf leaf_relativeHlawka320Band0BoxCap560571_21)))
      (.leaf leaf_relativeHlawka320Band0BoxCap560571_22))
    (.split 2 true
      (.split 1 true
        (.split 2 false
          (.leaf leaf_relativeHlawka320Band0BoxCap560571_23)
          (.leaf leaf_relativeHlawka320Band0BoxCap560571_24))
        (.leaf leaf_relativeHlawka320Band0BoxCap560571_25))
      (.leaf leaf_relativeHlawka320Band0BoxCap560571_26))

private def supportIndex_relativeHlawka320Band0BoxCap560571 {n : ℕ} (start : ℕ) (h : start+n≤180)
    (j : Fin n) : Fin 180 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band0BoxCap560571_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560571.support (supportIndex_relativeHlawka320Band0BoxCap560571 0 (by decide) j)).witness).Valid supportGridRelative103d32n128 (103/71:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560571_through128 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560571.support (supportIndex_relativeHlawka320Band0BoxCap560571 64 (by decide) j)).witness).Valid supportGridRelative103d32n128 (103/71:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560571_through180 : ∀ j : Fin 52, ((model_relativeHlawka320Band0BoxCap560571.support (supportIndex_relativeHlawka320Band0BoxCap560571 128 (by decide) j)).witness).Valid supportGridRelative103d32n128 (103/71:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560571 : ∀ j, ((model_relativeHlawka320Band0BoxCap560571.support j).witness).Valid supportGridRelative103d32n128 (103/71:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560571 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560571_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560571 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560571_through128 a
    rwa [hEq] at hValid
  by_cases ht180 : j.val<180
  · let a : Fin 52 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560571 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560571_through180 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band0BoxCap560571_0_valid : leaf_relativeHlawka320Band0BoxCap560571_0.Valid model_relativeHlawka320Band0BoxCap560571 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560571) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560571_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560571_1_valid : leaf_relativeHlawka320Band0BoxCap560571_1.Valid model_relativeHlawka320Band0BoxCap560571 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560571) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka320Band0BoxCap560571_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560571_2_valid : leaf_relativeHlawka320Band0BoxCap560571_2.Valid model_relativeHlawka320Band0BoxCap560571 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560571) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560571_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560571_3_valid : leaf_relativeHlawka320Band0BoxCap560571_3.Valid model_relativeHlawka320Band0BoxCap560571 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560571) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka320Band0BoxCap560571_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560571_4_valid : leaf_relativeHlawka320Band0BoxCap560571_4.Valid model_relativeHlawka320Band0BoxCap560571 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560571) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560571_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560571_5_valid : leaf_relativeHlawka320Band0BoxCap560571_5.Valid model_relativeHlawka320Band0BoxCap560571 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560571) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560571_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560571_6_valid : leaf_relativeHlawka320Band0BoxCap560571_6.Valid model_relativeHlawka320Band0BoxCap560571 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560571) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560571_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560571_7_valid : leaf_relativeHlawka320Band0BoxCap560571_7.Valid model_relativeHlawka320Band0BoxCap560571 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560571) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560571_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560571_8_valid : leaf_relativeHlawka320Band0BoxCap560571_8.Valid model_relativeHlawka320Band0BoxCap560571 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560571) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560571_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560571_9_valid : leaf_relativeHlawka320Band0BoxCap560571_9.Valid model_relativeHlawka320Band0BoxCap560571 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560571) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560571_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560571_10_valid : leaf_relativeHlawka320Band0BoxCap560571_10.Valid model_relativeHlawka320Band0BoxCap560571 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560571) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560571_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560571_11_valid : leaf_relativeHlawka320Band0BoxCap560571_11.Valid model_relativeHlawka320Band0BoxCap560571 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560571) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560571_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560571_12_valid : leaf_relativeHlawka320Band0BoxCap560571_12.Valid model_relativeHlawka320Band0BoxCap560571 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560571) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560571_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560571_13_valid : leaf_relativeHlawka320Band0BoxCap560571_13.Valid model_relativeHlawka320Band0BoxCap560571 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560571) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560571_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560571_14_valid : leaf_relativeHlawka320Band0BoxCap560571_14.Valid model_relativeHlawka320Band0BoxCap560571 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560571) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560571_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560571_15_valid : leaf_relativeHlawka320Band0BoxCap560571_15.Valid model_relativeHlawka320Band0BoxCap560571 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560571) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560571_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560571_16_valid : leaf_relativeHlawka320Band0BoxCap560571_16.Valid model_relativeHlawka320Band0BoxCap560571 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560571) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560571_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560571_17_valid : leaf_relativeHlawka320Band0BoxCap560571_17.Valid model_relativeHlawka320Band0BoxCap560571 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560571) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560571_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560571_18_valid : leaf_relativeHlawka320Band0BoxCap560571_18.Valid model_relativeHlawka320Band0BoxCap560571 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560571) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560571_18 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560571_19_valid : leaf_relativeHlawka320Band0BoxCap560571_19.Valid model_relativeHlawka320Band0BoxCap560571 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560571) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560571_19 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560571_20_valid : leaf_relativeHlawka320Band0BoxCap560571_20.Valid model_relativeHlawka320Band0BoxCap560571 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560571) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560571_20 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560571_21_valid : leaf_relativeHlawka320Band0BoxCap560571_21.Valid model_relativeHlawka320Band0BoxCap560571 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560571) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560571_21 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560571_22_valid : leaf_relativeHlawka320Band0BoxCap560571_22.Valid model_relativeHlawka320Band0BoxCap560571 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560571) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560571_22 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560571_23_valid : leaf_relativeHlawka320Band0BoxCap560571_23.Valid model_relativeHlawka320Band0BoxCap560571 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560571) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560571_23 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560571_24_valid : leaf_relativeHlawka320Band0BoxCap560571_24.Valid model_relativeHlawka320Band0BoxCap560571 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560571) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560571_24 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560571_25_valid : leaf_relativeHlawka320Band0BoxCap560571_25.Valid model_relativeHlawka320Band0BoxCap560571 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560571) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560571_25 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560571_26_valid : leaf_relativeHlawka320Band0BoxCap560571_26.Valid model_relativeHlawka320Band0BoxCap560571 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560571) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560571_26 (by decide +kernel)

private theorem valid_relativeHlawka320Band0BoxCap560571 : tree_relativeHlawka320Band0BoxCap560571.Valid model_relativeHlawka320Band0BoxCap560571 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560571_0_valid,⟨leaf_relativeHlawka320Band0BoxCap560571_1_valid,leaf_relativeHlawka320Band0BoxCap560571_2_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560571_3_valid,⟨leaf_relativeHlawka320Band0BoxCap560571_4_valid,leaf_relativeHlawka320Band0BoxCap560571_5_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560571_6_valid,leaf_relativeHlawka320Band0BoxCap560571_7_valid⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560571_8_valid,⟨leaf_relativeHlawka320Band0BoxCap560571_9_valid,leaf_relativeHlawka320Band0BoxCap560571_10_valid⟩⟩,⟨leaf_relativeHlawka320Band0BoxCap560571_11_valid,⟨leaf_relativeHlawka320Band0BoxCap560571_12_valid,leaf_relativeHlawka320Band0BoxCap560571_13_valid⟩⟩⟩⟩⟩⟩,leaf_relativeHlawka320Band0BoxCap560571_14_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560571_15_valid,leaf_relativeHlawka320Band0BoxCap560571_16_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560571_17_valid,leaf_relativeHlawka320Band0BoxCap560571_18_valid⟩,leaf_relativeHlawka320Band0BoxCap560571_19_valid⟩⟩,⟨leaf_relativeHlawka320Band0BoxCap560571_20_valid,leaf_relativeHlawka320Band0BoxCap560571_21_valid⟩⟩,leaf_relativeHlawka320Band0BoxCap560571_22_valid⟩,⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560571_23_valid,leaf_relativeHlawka320Band0BoxCap560571_24_valid⟩,leaf_relativeHlawka320Band0BoxCap560571_25_valid⟩,leaf_relativeHlawka320Band0BoxCap560571_26_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band0BoxCap560571 (p : ℝ) (hpa : (2059/640 : ℝ)≤p) (hpb : p≤(103/32 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (120351659/102950000 : ℝ) (295489101/128687500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0BoxCap560571.orders model_relativeHlawka320Band0BoxCap560571.signs := by
    simpa only [model_relativeHlawka320Band0BoxCap560571,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0BoxCap560571.orders model_relativeHlawka320Band0BoxCap560571.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0BoxCap560571.orders model_relativeHlawka320Band0BoxCap560571.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0BoxCap560571.caps j).Valid (2059/640 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0BoxCap560570_0_valid
    · exact cap_relativeHlawka320Band0BoxCap560570_2_valid
    · exact cap_relativeHlawka320Band0BoxCap560570_4_valid
    · exact cap_relativeHlawka320Band0BoxCap560570_5_valid
    · exact cap_relativeHlawka320Band0BoxCap560570_6_valid
    · exact cap_relativeHlawka320Band0BoxCap560570_9_valid
    · exact cap_relativeHlawka320Band0BoxCap560570_7_valid
    · exact cap_relativeHlawka320Band0BoxCap560570_8_valid
    · exact cap_relativeHlawka320Band0BoxCap560570_11_valid
    · exact cap_relativeHlawka320Band0BoxCap560570_13_valid
    · exact cap_relativeHlawka320Band0BoxCap560570_12_valid
  have hExtra : model_relativeHlawka320Band0BoxCap560571.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0BoxCap560571.extra.bound := by
    simp only [model_relativeHlawka320Band0BoxCap560571,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0BoxCap560571.signs i (model_relativeHlawka320Band0BoxCap560571.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0BoxCap560571 p (2059/640 : ℝ) (103/32:ℚ) (103/71:ℚ) supportGridRelative103d32n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative103d32n128,support_relativeHlawka320Band0BoxCap560571,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0BoxCap560571 valid_relativeHlawka320Band0BoxCap560571
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (2059/640 : ℝ)≤p) (hb : p≤(103/32 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,1,0]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (120351659/102950000 : ℝ) (295489101/128687500 : ℝ) (709413/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320Band0BoxCap560570 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band0BoxCap560571 p ha hb X h he ht

#print axioms solution
