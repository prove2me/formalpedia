-- Prove2me | solution 1 for Hlawka330.b0r43
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:14:15.323842+00:00
-- url     : https://prove2.me/submissions/a220e5d4-c0d7-4978-b398-8f4520c94930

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

def gridExponentsRelative1063d320n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10111960139920, 10111960139923), (10224294703675, 10224294703678), (10337002048786, 10337002048789),
  (10450080552483, 10450080552486), (10563528611319, 10563528611322), (10677344640800, 10677344640803), (10791527075019, 10791527075022),
  (10906074366300, 10906074366303), (11020984984856, 11020984984859), (11136257418452, 11136257418455), (11251890172074, 11251890172077),
  (11367881767617, 11367881767620), (11484230743570, 11484230743573), (11600935654712, 11600935654715), (11717995071819, 11717995071822),
  (11835407581378, 11835407581381), (11953171785300, 11953171785303), (12071286300655, 12071286300658), (12189749759395, 12189749759398),
  (12308560808103, 12308560808106), (12427718107731, 12427718107734), (12547220333356, 12547220333359), (12667066173938, 12667066173941),
  (12787254332079, 12787254332082), (12907783523800, 12907783523803), (13028652478305, 13028652478308), (13149859937771, 13149859937774),
  (13271404657125, 13271404657128), (13393285403838, 13393285403841), (13515500957718, 13515500957721), (13638050110709, 13638050110712),
  (13760931666695, 13760931666698), (13884144441306, 13884144441309), (14007687261735, 14007687261738), (14131558966550, 14131558966553),
  (14255758405516, 14255758405519), (14380284439419, 14380284439422), (14505135939895, 14505135939898), (14630311789261, 14630311789264),
  (14755810880351, 14755810880354), (14881632116353, 14881632116356), (15007774410657, 15007774410660), (15134236686692, 15134236686695),
  (15261017877782, 15261017877785), (15388116926997, 15388116927000), (15515532787003, 15515532787006), (15643264419927, 15643264419930),
  (15771310797213, 15771310797216), (15899670899490, 15899670899493), (16028343716432, 16028343716435), (16157328246635, 16157328246638),
  (16286623497484, 16286623497487), (16416228485028, 16416228485031), (16546142233857, 16546142233860), (16676363776983, 16676363776986),
  (16806892155721, 16806892155724), (16937726419569, 16937726419572), (17068865626100, 17068865626103), (17200308840847, 17200308840850),
  (17332055137194, 17332055137197), (17464103596270, 17464103596273), (17596453306841, 17596453306844), (17729103365209, 17729103365212),
  (17862052875109, 17862052875112), (17995300947611, 17995300947614), (18128846701018, 18128846701021), (18262689260778, 18262689260781),
  (18396827759381, 18396827759384), (18531261336273, 18531261336276), (18665989137763, 18665989137766), (18801010316931, 18801010316934),
  (18936324033546, 18936324033549), (19071929453977, 19071929453980), (19207825751105, 19207825751108), (19344012104249, 19344012104252),
  (19480487699076, 19480487699079), (19617251727524, 19617251727527), (19754303387724, 19754303387727), (19891641883924, 19891641883927),
  (20029266426408, 20029266426411), (20167176231426, 20167176231429), (20305370521120, 20305370521123), (20443848523449, 20443848523452),
  (20582609472121, 20582609472124), (20721652606523, 20721652606526), (20860977171650, 20860977171653), (21000582418039, 21000582418042),
  (21140467601707, 21140467601710), (21280631984076, 21280631984079), (21421074831919, 21421074831922), (21561795417291, 21561795417294),
  (21702793017468, 21702793017471), (21844066914888, 21844066914891), (21985616397087, 21985616397090), (22127440756644, 22127440756647),
  (22269539291122, 22269539291125), (22411911303009, 22411911303012), (22554556099661, 22554556099664), (22697472993251, 22697472993254),
  (22840661300711, 22840661300714), (22984120343677, 22984120343680), (23127849448441, 23127849448444), (23271847945894, 23271847945897),
  (23416115171479, 23416115171482), (23560650465136, 23560650465139), (23705453171257, 23705453171260), (23850522638634, 23850522638637),
  (23995858220411, 23995858220414), (24141459274039, 24141459274042), (24287325161226, 24287325161229), (24433455247893, 24433455247896),
  (24579848904130, 24579848904133), (24726505504146, 24726505504149), (24873424426233, 24873424426236), (25020605052714, 25020605052717),
  (25168046769908, 25168046769911), (25315748968082, 25315748968085), (25463711041414, 25463711041417), (25611932387949, 25611932387952),
  (25760412409560, 25760412409563), (25909150511909, 25909150511912), (26058146104405, 26058146104408), (26207398600170, 26207398600173),
  (26356907415997, 26356907416000), (26506671972315, 26506671972318), (26656691693150, 26656691693153), (26806966006090, 26806966006093),
  (26957494342249, 26957494342252)
]

def supportGridRelative1063d320n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative1063d320n128[i.val]!⟩

theorem supportGridValidRelative1063d320n128 : supportGridRelative1063d320n128.Valid (1063/743:ℚ) (1063/743:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (531/160 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (232269889797/1000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (50041997203/312500000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (1232269889797/1000000000000 : ℝ) ^ (531/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1232269889797/1000000000000:ℚ)) (y:=(2:ℚ)) (p:=(531/160:ℚ)) ⟨1232269889797, 1000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6962021404233/5000000000000 : ℝ) ^ (531/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6962021404233/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(531/160:ℚ)) ⟨6962021404233, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (531/160 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(234770611/194700000:ℚ),(287042047/129800000:ℚ),(22401/31250:ℚ),(232269889797/1000000000000:ℚ),(50041997203/312500000000:ℚ)⟩
private def cap_relativeHlawka330Band0Box0430_0 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(12159/25000000:ℚ),(30321/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0430_0_valid : cap_relativeHlawka330Band0Box0430_0.Valid (531/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0430_0) (p:=(531/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(251657637/250000000000:ℚ)⟩,⟨(1008850487/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1008850487/10000000000000:ℚ),(251657637/250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0430_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(30321/12500000:ℚ),(30321/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0430_1_valid : cap_relativeHlawka330Band0Box0430_1.Valid (531/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0430_1) (p:=(531/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(251657637/250000000000:ℚ)⟩,⟨(251657637/250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(251657637/250000000000:ℚ),(251657637/250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0430_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4998787929101/5000000000000:ℚ),(436499/100000000:ℚ),(242551/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0430_2_valid : cap_relativeHlawka330Band0Box0430_2.Valid (531/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0430_2) (p:=(531/160:ℚ)) (caps:=![⟨(1008850487/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1008850487/10000000000000:ℚ),(251657637/250000000000:ℚ)⟩,⟨(251657637/250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(251657637/250000000000:ℚ),(251657637/250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0430_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9975904911779/10000000000000:ℚ),(242397/100000000:ℚ),(86807/4000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0430_3_valid : cap_relativeHlawka330Band0Box0430_3.Valid (531/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0430_3) (p:=(531/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(251657637/250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3138798421/312500000000:ℚ)⟩,⟨(251657637/250000000000:ℚ),(251657637/250000000000:ℚ)⟩,⟨(251657637/250000000000:ℚ),(3138798421/312500000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0430_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9975904911779/10000000000000:ℚ),(86807/4000000:ℚ),(242397/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0430_4_valid : cap_relativeHlawka330Band0Box0430_4.Valid (531/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0430_4) (p:=(531/160:ℚ)) (caps:=![⟨(251657637/250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(251657637/250000000000:ℚ),(251657637/250000000000:ℚ)⟩,⟨(3138798421/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3138798421/312500000000:ℚ),(251657637/250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0430_5 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2500000001037/2500000000000:ℚ),(30321/12500000:ℚ),(1206371/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0430_5_valid : cap_relativeHlawka330Band0Box0430_5.Valid (531/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0430_5) (p:=(531/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3138798421/312500000000:ℚ)⟩,⟨(251657637/250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(251657637/250000000000:ℚ),(3138798421/312500000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0430_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2500000001037/2500000000000:ℚ),(1206371/100000000:ℚ),(30321/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0430_6_valid : cap_relativeHlawka330Band0Box0430_6.Valid (531/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0430_6) (p:=(531/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(251657637/250000000000:ℚ)⟩,⟨(3138798421/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3138798421/312500000000:ℚ),(251657637/250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0430_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4987952454101/5000000000000:ℚ),(86807/4000000:ℚ),(150691/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0430_7_valid : cap_relativeHlawka330Band0Box0430_7.Valid (531/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0430_7) (p:=(531/160:ℚ)) (caps:=![⟨(251657637/250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(251657637/250000000000:ℚ),(3138798421/312500000000:ℚ)⟩,⟨(3138798421/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3138798421/312500000000:ℚ),(3138798421/312500000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0430_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4987952454101/5000000000000:ℚ),(150691/12500000:ℚ),(86807/4000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0430_8_valid : cap_relativeHlawka330Band0Box0430_8.Valid (531/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0430_8) (p:=(531/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(251657637/250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3138798421/312500000000:ℚ)⟩,⟨(3138798421/312500000000:ℚ),(251657637/250000000000:ℚ)⟩,⟨(3138798421/312500000000:ℚ),(3138798421/312500000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0430_9 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2500000001037/2500000000000:ℚ),(1206371/100000000:ℚ),(1206371/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0430_9_valid : cap_relativeHlawka330Band0Box0430_9.Valid (531/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0430_9) (p:=(531/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3138798421/312500000000:ℚ)⟩,⟨(3138798421/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3138798421/312500000000:ℚ),(3138798421/312500000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band0Box0430 : ChartReplay 128 69 10 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative1063d320n128 (by decide) (1063/743:ℚ) 11901048492492957860736766845694721633170230746512510156691706401554939267616474190685872013725746869224319871681826373094061738847669068812396560882057727363223612630085626522095947130751170774582247299032257186172586323697255886941720222814324926307135496923712758273797935152004924820489642671802975188343846585724803913871221718070552236155909915933835806840143537908925362343923116617809300564752721893445303810723465930370820915224558139263159645208049424261955423934967529959995848660629191584301751972716514750289603844584303610223368943534363245201592168100058573722710970580701963635390252428421406062867058908340396625399249664314060154006271261964728552025649077077237130074264214447634292863331883580710186993531873625889761966994080921065441280755390899688924058062736012954795386126935906421414953291434826978727859527607329816274331543615499276410179781480933752472687276679367029328380867450912133497486071515082840189516980616875929967675439894363165886347197136511041868928670536835554268799914112657070462467432959530864050694802676153074609071750176536292739157648798385595704624456843100661208425001794091825694182464381077426709933580087413538479513834988849175215492055072914661893200985603945178928332803387031051556504160562912370409472134660509604306669252480097530897241888795262956836203589938246821958381020428620419243062527358514279896237523005410291455488130821694926711751317966164550326198413699825983721245049825162645644986279553362280339610735494373591913428327430261568916168425795536598912684718562707777957643428292778390063267988015402942172926558258937031411684625799843232498509961126968528565562683910295097908390453851167806747275761983793644321593441739538433070516526530393106113541885175183231074044273333509066455241368013912283723162837 j.val
  caps := ![cap_relativeHlawka330Band0Box0430_0,cap_relativeHlawka330Band0Box0430_1,cap_relativeHlawka330Band0Box0430_2,cap_relativeHlawka330Band0Box0430_3,cap_relativeHlawka330Band0Box0430_4,cap_relativeHlawka330Band0Box0430_5,cap_relativeHlawka330Band0Box0430_6,cap_relativeHlawka330Band0Box0430_7,cap_relativeHlawka330Band0Box0430_8,cap_relativeHlawka330Band0Box0430_9]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0430_0 : ReplayLeaf 69 10 := (decodeReplayLeaf 16 3676660902799238613728616966635098124013410421800548652523064844608865905490910129904503311387126315661619238767536781829788585773701237371571898323140469953506271634637182711342748817218472863433807104518718944936527935151612429146940390279450753 (-343536582319116512805609/81125000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0430_1 : ReplayLeaf 69 10 := (decodeReplayLeaf 16 3676557835091773991682659463692047727513934197339626839876757735497178600533661089330603571240941969873876988973866772574078515537278618489686629628947483791062470547303213319850086069239362204862899035770264972834519124229621512325359621227503874 (-687053900561933579775591/162250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0430_2 : ReplayLeaf 69 10 := (decodeReplayLeaf 16 3676735761680020785432085752390328857812736284605972078876863964217200773015177116488819784771614897777554930812527716716254210764283778561659691202670828409060086320846563793432776421704249228431893217887764193438275839469949344852753476170899714 (-343543573476840145365009/81125000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0430_3 : ReplayLeaf 69 10 := (decodeReplayLeaf 16 3672396681522481207076161426059027820444370405376180982727583223614021990804053003494355778250585429320649889722736783337456556604845944480736074191230571150909724829459021356794813805432661789159866233520156574025201459557095602494347624683012353 (-85784535009921910266087/20281250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0430_4 : ReplayLeaf 69 10 := (decodeReplayLeaf 16 3676761678376741629263849384170636684376891895743342011481518056341117785592184522445071952640375028368846883556683699296664703474329750437555280808291911681454430658406689903080951486945668352728885397711274660442371487758792498300684921530048769 (-171772998143100988989717/40562500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0430_5 : ReplayLeaf 69 10 := (decodeReplayLeaf 16 3676797128250348346252708251450998722944408560225039130843534019898724217542807470760709161160716523181587166342664738100596425039069371806833311654514923213135421760834771866238690391000002377237247662942144190889659360834977074363391369725997184 (-687098612457864818606589/162250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0430_6 : ReplayLeaf 69 10 := (decodeReplayLeaf 16 3676228054893591579194416593519470502702778076749590338273968690000686547616169615781053898765772804191342719328858215783885825213664932762592688258738204109855181142954390866046152662040509843142209744607854007827695148254134481208792470669058310 (-343496141494939736768859/81125000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0430_7 : ReplayLeaf 69 10 := (decodeReplayLeaf 16 3676045283576109658385086571168313544331459684058097764268075193799217462150075439253746899672670963853474952998113021104718616492832876140421978748921953907736173619304149435172142342086096681774609750941777603430724470253192264530717985166442626 (-6869581103824076631/1622500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0430_8 : ReplayLeaf 69 10 := (decodeReplayLeaf 16 3675609674695736697462208209245021371700294040723416023977244519437900568891056929003241876974810938114271738701048510389473977547441666555923218061983830192015061088637097080425720462712522152546942437882593942219427644390711788638992854379344002 (-686876711831339663369391/162250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0430_9 : ReplayLeaf 69 10 := (decodeReplayLeaf 16 3674290137152104611682778218323951162197767400314048804143245881531325912350682962668582427254008967202211385305268123276331593889920287871899076235141937869757726499852259066567300882776187592509909835523693151855602724019597777164709319359348866 (-13732602281361911043/3245000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0430_10 : ReplayLeaf 69 10 := (decodeReplayLeaf 16 3673975229751739327232376278214427340989057278659751407750075216565503962369898955226507218910474055441788279908690522441048303142929935272200624854218873286617727177871031029817220127597571226563117012435782456663611547068701234938049724605382786 (-43940562557714793/10384000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0430_11 : ReplayLeaf 69 10 := (decodeReplayLeaf 16 3672843620818003009503181993746537772196814104549344892025158969184896662018757200817785898757386853260204796552322065105752523645245286142992697116970453569070093551504976951232507530272176905212948497645629870559116376665685256233867555484188802 (-343179904090691264602509/81125000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0430 : ChartTree 69 10 :=
  .split 0 true
    (.split 1 true
      (.split 2 false
        (.split 0 false
          (.split 1 false
            (.split 2 true
              (.split 0 false
                (.leaf leaf_relativeHlawka330Band0Box0430_0)
                (.split 1 false
                  (.leaf leaf_relativeHlawka330Band0Box0430_1)
                  (.leaf leaf_relativeHlawka330Band0Box0430_2)))
              (.leaf leaf_relativeHlawka330Band0Box0430_3))
            (.leaf leaf_relativeHlawka330Band0Box0430_4))
          (.leaf leaf_relativeHlawka330Band0Box0430_5))
        (.leaf leaf_relativeHlawka330Band0Box0430_6))
      (.leaf leaf_relativeHlawka330Band0Box0430_7))
    (.split 1 true
      (.split 2 false
        (.split 1 false
          (.leaf leaf_relativeHlawka330Band0Box0430_8)
          (.leaf leaf_relativeHlawka330Band0Box0430_9))
        (.leaf leaf_relativeHlawka330Band0Box0430_10))
      (.leaf leaf_relativeHlawka330Band0Box0430_11))

private def supportIndex_relativeHlawka330Band0Box0430 {n : ℕ} (start : ℕ) (h : start+n≤69)
    (j : Fin n) : Fin 69 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box0430_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0430.support (supportIndex_relativeHlawka330Band0Box0430 0 (by decide) j)).witness).Valid supportGridRelative1063d320n128 (1063/743:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0430_through69 : ∀ j : Fin 5, ((model_relativeHlawka330Band0Box0430.support (supportIndex_relativeHlawka330Band0Box0430 64 (by decide) j)).witness).Valid supportGridRelative1063d320n128 (1063/743:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0430 : ∀ j, ((model_relativeHlawka330Band0Box0430.support j).witness).Valid supportGridRelative1063d320n128 (1063/743:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0430 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0430_through64 a
    rwa [hEq] at hValid
  by_cases ht69 : j.val<69
  · let a : Fin 5 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0430 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0430_through69 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box0430_0_valid : leaf_relativeHlawka330Band0Box0430_0.Valid model_relativeHlawka330Band0Box0430 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0430) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 false false) leaf_relativeHlawka330Band0Box0430_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0430_1_valid : leaf_relativeHlawka330Band0Box0430_1.Valid model_relativeHlawka330Band0Box0430 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0430) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 false false) leaf_relativeHlawka330Band0Box0430_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0430_2_valid : leaf_relativeHlawka330Band0Box0430_2.Valid model_relativeHlawka330Band0Box0430 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0430) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 false true) leaf_relativeHlawka330Band0Box0430_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0430_3_valid : leaf_relativeHlawka330Band0Box0430_3.Valid model_relativeHlawka330Band0Box0430 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0430) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka330Band0Box0430_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0430_4_valid : leaf_relativeHlawka330Band0Box0430_4.Valid model_relativeHlawka330Band0Box0430 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0430) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false true) leaf_relativeHlawka330Band0Box0430_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0430_5_valid : leaf_relativeHlawka330Band0Box0430_5.Valid model_relativeHlawka330Band0Box0430 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0430) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true) leaf_relativeHlawka330Band0Box0430_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0430_6_valid : leaf_relativeHlawka330Band0Box0430_6.Valid model_relativeHlawka330Band0Box0430 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0430) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band0Box0430_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0430_7_valid : leaf_relativeHlawka330Band0Box0430_7.Valid model_relativeHlawka330Band0Box0430 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0430) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka330Band0Box0430_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0430_8_valid : leaf_relativeHlawka330Band0Box0430_8.Valid model_relativeHlawka330Band0Box0430 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0430) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka330Band0Box0430_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0430_9_valid : leaf_relativeHlawka330Band0Box0430_9.Valid model_relativeHlawka330Band0Box0430 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0430) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band0Box0430_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0430_10_valid : leaf_relativeHlawka330Band0Box0430_10.Valid model_relativeHlawka330Band0Box0430 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0430) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band0Box0430_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0430_11_valid : leaf_relativeHlawka330Band0Box0430_11.Valid model_relativeHlawka330Band0Box0430 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0430) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true true) leaf_relativeHlawka330Band0Box0430_11 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0430 : tree_relativeHlawka330Band0Box0430.Valid model_relativeHlawka330Band0Box0430 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0430_0_valid,⟨leaf_relativeHlawka330Band0Box0430_1_valid,leaf_relativeHlawka330Band0Box0430_2_valid⟩⟩,leaf_relativeHlawka330Band0Box0430_3_valid⟩,leaf_relativeHlawka330Band0Box0430_4_valid⟩,leaf_relativeHlawka330Band0Box0430_5_valid⟩,leaf_relativeHlawka330Band0Box0430_6_valid⟩,leaf_relativeHlawka330Band0Box0430_7_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band0Box0430_8_valid,leaf_relativeHlawka330Band0Box0430_9_valid⟩,leaf_relativeHlawka330Band0Box0430_10_valid⟩,leaf_relativeHlawka330Band0Box0430_11_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0430 (p : ℝ) (hpa : (531/160 : ℝ)≤p) (hpb : p≤(1063/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (234770611/194700000 : ℝ) (287042047/129800000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0430.orders model_relativeHlawka330Band0Box0430.signs := by
    simpa only [model_relativeHlawka330Band0Box0430,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0430.orders model_relativeHlawka330Band0Box0430.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0430.orders model_relativeHlawka330Band0Box0430.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0430.caps j).Valid (531/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0430_0_valid
    · exact cap_relativeHlawka330Band0Box0430_1_valid
    · exact cap_relativeHlawka330Band0Box0430_2_valid
    · exact cap_relativeHlawka330Band0Box0430_3_valid
    · exact cap_relativeHlawka330Band0Box0430_4_valid
    · exact cap_relativeHlawka330Band0Box0430_5_valid
    · exact cap_relativeHlawka330Band0Box0430_6_valid
    · exact cap_relativeHlawka330Band0Box0430_7_valid
    · exact cap_relativeHlawka330Band0Box0430_8_valid
    · exact cap_relativeHlawka330Band0Box0430_9_valid
  have hExtra : model_relativeHlawka330Band0Box0430.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0430.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0430,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0430.signs i (model_relativeHlawka330Band0Box0430.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0430 p (531/160 : ℝ) (1063/320:ℚ) (1063/743:ℚ) supportGridRelative1063d320n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative1063d320n128,support_relativeHlawka330Band0Box0430,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0430 valid_relativeHlawka330Band0Box0430
private def cap_relativeHlawka330Band0Box0431_3 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(2499393964641/2500000000000:ℚ),(436499/100000000:ℚ),(6079/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0431_3_valid : cap_relativeHlawka330Band0Box0431_3.Valid (531/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0431_3) (p:=(531/160:ℚ)) (caps:=![⟨(1008850487/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1008850487/10000000000000:ℚ),(1008850487/10000000000000:ℚ)⟩,⟨(251657637/250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(251657637/250000000000:ℚ),(1008850487/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0431_4 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4997576032407/5000000000000:ℚ),(436469/100000000:ℚ),(436469/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0431_4_valid : cap_relativeHlawka330Band0Box0431_4.Valid (531/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0431_4) (p:=(531/160:ℚ)) (caps:=![⟨(1008850487/10000000000000:ℚ),(1008850487/10000000000000:ℚ)⟩,⟨(1008850487/10000000000000:ℚ),(251657637/250000000000:ℚ)⟩,⟨(251657637/250000000000:ℚ),(1008850487/10000000000000:ℚ)⟩,⟨(251657637/250000000000:ℚ),(251657637/250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0431_6 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(30321/12500000:ℚ),(12159/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0431_6_valid : cap_relativeHlawka330Band0Box0431_6.Valid (531/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0431_6) (p:=(531/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1008850487/10000000000000:ℚ)⟩,⟨(251657637/250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(251657637/250000000000:ℚ),(1008850487/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0431_7 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4998787929101/5000000000000:ℚ),(242551/100000000:ℚ),(436499/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0431_7_valid : cap_relativeHlawka330Band0Box0431_7.Valid (531/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0431_7) (p:=(531/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1008850487/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(251657637/250000000000:ℚ)⟩,⟨(251657637/250000000000:ℚ),(1008850487/10000000000000:ℚ)⟩,⟨(251657637/250000000000:ℚ),(251657637/250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0431_10 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2487961403007/2500000000000:ℚ),(1084329/50000000:ℚ),(1084329/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0431_10_valid : cap_relativeHlawka330Band0Box0431_10.Valid (531/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0431_10) (p:=(531/160:ℚ)) (caps:=![⟨(251657637/250000000000:ℚ),(251657637/250000000000:ℚ)⟩,⟨(251657637/250000000000:ℚ),(3138798421/312500000000:ℚ)⟩,⟨(3138798421/312500000000:ℚ),(251657637/250000000000:ℚ)⟩,⟨(3138798421/312500000000:ℚ),(3138798421/312500000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band0Box0431 : ChartReplay 128 170 14 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative1063d320n128 (by decide) (1063/743:ℚ) 627716329143728839581494938743372493992134363685021178277361466860380957356717686626095313162439546994679280589032231000151218687036738120317873754846279854169956111441239068730440769910132622006996343550466120797700512625786060216776088237599036203050831070899874229769945402071699204727624421097552060308870558097892955845101494142527998301799876703692402123700743704541327299935106919473965449081658947316641049690180454996062987199656191840196581043155359869410902277579282608447783558078396250868306951079778265081211163923810180936331687186159549991879819377618365503420873237461759503072888810486089336781292912623776509436283997090492378722688812785337323672874670116964166022202383956496547383052188714225239753706631792438645893040872789986173681406633210363937000756884755526089891784854624382758035777961699001205843706403101680728583501193579186196154438108685895856758311889609304185829861991934760690226057301069259530576636144213830105689070753742259565805576180393423428171091845510343920375482525387606989516687355988119856835057568346954317139975874297711343176902256920282260522119069495668548733629476419821175340184525389883889088709103764773171538024837478515662253970419123390110607362440476800571675309185005207583251899968441564859080062617607612368002586204487195721005873107741540221881803234036606028031534425163033911314232016061321498590062049945824481205465676618873686560211610916224106460900912626823609506596032420967154060184307037985022594530898861913902508221259015885766135634510175041825321187999139384729766046201136191579968559298976963631458520557516462395375099266954153189175974984837713504247037277482515455091391120504110897267961610976516338916016530934339241663282312234375018108603960301041197225559526960089169953036425102126225729754338193049066776925842643258391884894665001063890258554836782166949737566026728697528773080570698158518716561688360354652304869372211061208905077614654325291306960148411671797979270768446556219405151128441421045227771111247302165968096606444856129285591860873305487052306495194497682608047412739035252539126664175380276922873253795547151748857367017983789670191463665323455990648122516060309986907435175865627606411986484779551601775261392348842805595479612216111762210333186427585238659723229188137315908019508057969878238893350828879677858767738771665018278166339050353016478451012294163778033746323330791815621388359556200046052111693769717251097814802456848732143225626244271156632032242664033925101137590931345250336675218498406967832054459482687001398521269580861764481584099990800904243887601351147548220519551027108821794609346659361409006039111362609077327573221643867053031858799296215575530925622981309120087757507381735465277290702674405248633364873819057659826822759218325931130985875077116321076907683535399941315529280663604556916342060572158063903385397740337503746309378966673009907119467885024732965728271697459415816686625495946007369858017183798568048501228510500085583389589087563722630682070545663235873047019968313117549234411165443539631421246155687775776313300032615943684513394361824040074301427196138404751787551740091450777105953662353384843956605918834149312963715889233915431262308830281256189592233520365892163267260616445415598391497047864492810930355215921945952961028496538445245041477515674828312495707233286736588374491140137143379765819928227458440998335826891383696404203897909765660282846366999884945488235396283412507268744843630243759850423938847959609117501112525944500904944604860406489792471169603982872261346406794037473283770345403074846344743955745021561747882415872452270166231318149649895588388461279774547627800564341673322136127771321228930814989231962758167360689357712660404435044898259841980328733048610465755630368199092741522650201348584198394624594530579183637725351814679857527862522544432663666012578261420119656691562121595796950936255732117662144070065855859773745756140949260591097888484169268014990025994753661588478161441196141674975958375270361641186273468229253034123382499176507220569117632989744357615963121775429398807842476131524601724983221947676461428314692686946710835188608415986017319323534726090474504679306596909322743609206916963080162806900672689049926879482005709221687017816699485352298113264884346632318192008504761022258484782166663797398506037485575041385609118247370211819062600543355801756621844621908578919648905812403423538755324 j.val
  caps := ![cap_relativeHlawka330Band0Box0430_1,cap_relativeHlawka330Band0Box0430_0,cap_relativeHlawka330Band0Box0430_2,cap_relativeHlawka330Band0Box0431_3,cap_relativeHlawka330Band0Box0431_4,cap_relativeHlawka330Band0Box0430_4,cap_relativeHlawka330Band0Box0431_6,cap_relativeHlawka330Band0Box0431_7,cap_relativeHlawka330Band0Box0430_3,cap_relativeHlawka330Band0Box0430_6,cap_relativeHlawka330Band0Box0431_10,cap_relativeHlawka330Band0Box0430_7,cap_relativeHlawka330Band0Box0430_8,cap_relativeHlawka330Band0Box0430_9]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0431_0 : ReplayLeaf 170 14 := (decodeReplayLeaf 16 3676563565416678034436357199669369076567788512185342158752541871310110700362631830235277450832562227525478439511297180085553545676068656507401631041816965999713048120422654194428202138258944475687222238187438743374938789737099284304057236866818304 (-687054976022237791319391/162250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0431_1 : ReplayLeaf 170 14 := (decodeReplayLeaf 16 3676629151589888436404695748030395863703898817004038453155576721609936103272246530474526034143711623604364854860228792694118681702657554687374394900105849931452951049302030115276681507183709895282237686133330164001519171847653298522723774506557696 (-687067220570645734560627/162250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0431_2 : ReplayLeaf 170 14 := (decodeReplayLeaf 16 3676700494134933715165655680318197521650438585359901878249946902419867848197713675992990362856784530895417500743677211096366004157574201106701248779883647846828256692667679744515759163293637038724036626725102284617549190681373932338003195465011329 (-687080556190627254660627/162250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0431_3 : ReplayLeaf 170 14 := (decodeReplayLeaf 16 3676813589910978947774730645348602867260446202664005474199300769255124367426229270190882402842059612113868626033672555936628173442560627457504901508415769255903633714173851911113444924527879043017994609612959655731238124086299396131622427172008067 (-42943854774111583298157/10140625000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0431_4 : ReplayLeaf 170 14 := (decodeReplayLeaf 16 3676792622131219264096576222772477944831921864617638687474270880692870129392774092025760156858180029198547010867113756198776466558322414182122494542708006908777422542382476200526531376839317646978443021094054282393466837525776946966423370497089796 (-171774441949442283184881/40562500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0431_5 : ReplayLeaf 170 14 := (decodeReplayLeaf 16 3676813303394734328973817459654819359621166535950520643036564449130785333049604720996085930913896579829578655763295242584490427296137290822886082640346007086956090833628448001708203226423605458360682959464168615947241688741049105971294746293133572 (-85887705630914566894509/20281250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0431_6 : ReplayLeaf 170 14 := (decodeReplayLeaf 16 3676810021481380221343241024920147920944920684578559116762851205021863919284953163224350241842193138803127387610320383170358611236365210581131534670697293089712134855519270607145748148118192131977665710157984112606071217433846011297075549369098500 (-343550516520535977220863/81125000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0431_7 : ReplayLeaf 170 14 := (decodeReplayLeaf 16 3676814918304479779160899853382081827141116734403254171553299212352861621693321476457870165163241239268378569728276757706400527374067108747782161055010138757615918821055322765297772046660189254924887601424685757328695826302204975416461052134908164 (-343550968230843454975089/81125000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0431_8 : ReplayLeaf 170 14 := (decodeReplayLeaf 16 3675556851518901043027578745392066130679014049383566346354778823988871253042897629037327412994707929891844381926778373017846692190107717711744351379148859232464495761448192299470971954954702670778927710107660717066079558605627676918644609829396736 (-686866838307971190506589/162250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0431_9 : ReplayLeaf 170 14 := (decodeReplayLeaf 16 3676183566734797472199890992520742264991541225365705963032205819611208536336160091889839727087225135543650131191940527762028200639367278452988674805268639181389723906809556328491382754799375534347325585460050604642236743480854667710363393922363521 (-686983956099713790060627/162250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0431_10 : ReplayLeaf 170 14 := (decodeReplayLeaf 16 3676744357167375488362387204520357089499893139163610946500701615671992835642483082598209884085882198245885521852952630730341438080633321244138311328480729215414410515371415641989543400385670578994532919559673393576920962382102009327071102660600066 (-687088767417406768128447/162250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0431_11 : ReplayLeaf 170 14 := (decodeReplayLeaf 16 3675515046194038817785643562233588250408472364779735570563447902178858046015048576964856178399875949343546230581703722965543269856728446650392540876947578671076738104698257049558802890732054210111702632051261662418217547648832943370773129385566464 (-686859024569691332629629/162250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0431_12 : ReplayLeaf 170 14 := (decodeReplayLeaf 16 3676371391156967538083608232300889582148342044178610599052673426489138404922141965178283875165387858946952404171144586758987630650325537888281558941224890693749334122069005151159600735175920626131845975711270964405158145490631220700904489285550211 (-687019055381694284730609/162250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0431_13 : ReplayLeaf 170 14 := (decodeReplayLeaf 16 3676729901120460217324163505454022695668854842966516590231990665805723667792064589061894729966002328311428492100978243319989895617933776603972140232337958425632066071700841413713956036589302729765208785080118928502163746486209622819692554551124231 (-687086068440367433178447/162250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0431_14 : ReplayLeaf 170 14 := (decodeReplayLeaf 16 3676710444062720711408160218274547008573419796715310328572427999455062798533393769327176455079863817537371779064187687081774261561266236212393508483734613820556355753521598201041382645544984147514178382327960076542337113344453421897496573021348096 (-34354120672289187358701/8112500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0431_15 : ReplayLeaf 170 14 := (decodeReplayLeaf 16 3676646186283010436399067647513125083668546885329343612675963231170823760123339667106565624838119825374274727635545917717526069510137089082931703143015376471232233105720126353097330603645039129387926632342782941543252034300424449857587235260678274 (-687070408999699001802279/162250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0431_16 : ReplayLeaf 170 14 := (decodeReplayLeaf 16 3675869206319991582940539205528763920542826106004192351629722439317767528723120515844951227982989538362991902640592446060099446376857518753784418630572190495549556186366680532596945767457134430257911934014868517588730965628504033879875954923913344 (-343462604184501402718599/81125000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0431_17 : ReplayLeaf 170 14 := (decodeReplayLeaf 16 3673962961647060613673835170526310391643058704647420725398487895823247011039571903795222640397728345916807865763917417702117370508863235871224708608665866040698274740003571589260913929617125946765391095622080205154971451202929200780563616029364352 (-68656897579836528305127/16225000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0431_18 : ReplayLeaf 170 14 := (decodeReplayLeaf 16 3676522775922138753251428277933141700001964819163980815595629053639157946385009631289399242668118603882080006901284844604175915327204384268716406257956131135110718735128920233338923113708232165179050048900325042593778298711354164778231295418368128 (-343523680031928685277019/81125000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0431_19 : ReplayLeaf 170 14 := (decodeReplayLeaf 16 3676221204550639519296040237970995373826442471337260646386191528766062156302777420358584124209452432677794110800872367510616968382188257937920338903479002425449993687823532410448068526093697303026821985111265978492859908810718471541910528935395456 (-686990995175352583680609/162250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0431_20 : ReplayLeaf 170 14 := (decodeReplayLeaf 16 3676180571337688833525828706194766278165960750194926407166632838816765997973624189012320144775630107188040285016404817406324568104534068734325023065177594591139460385803674833557175000399637581497505311991663239496369485061905888959922981834588288 (-686983389117139782573429/162250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0431_21 : ReplayLeaf 170 14 := (decodeReplayLeaf 16 3676820492347794347019507304551442117426610992011333409977418937477965724486065978854568108679398816400702112015340823166580725091302438478962560228130161104914593805815259451851309073377270127598296045418490363218097708860000282333115584151380233 (-171775744142715351733467/40562500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0431_22 : ReplayLeaf 170 14 := (decodeReplayLeaf 16 3672177157984822963829733715742071919145889066450432013648241739841234666124510741810600539789893702266066642255300171876338341277406371949228046479916709460734220860951779742218844694664128224887260805251070283124209040504368653873750261396807810 (-13724705241223489416423/3245000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0431_23 : ReplayLeaf 170 14 := (decodeReplayLeaf 16 3676726332690861645678195637150932168356939620179839776745872546426829482131320454013653333882993541293882602656615767364555864209276218520129845169283588729130940730538966755809579603027907907104628506668805847473296082612554800302940162061852941 (-343542690866936668552509/81125000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0431 : ChartTree 170 14 :=
  .split 2 true
    (.split 1 true
      (.split 0 false
        (.split 0 true
          (.split 1 false
            (.split 2 false
              (.split 1 false
                (.leaf leaf_relativeHlawka330Band0Box0431_0)
                (.split 2 false
                  (.leaf leaf_relativeHlawka330Band0Box0431_1)
                  (.split 0 false
                    (.leaf leaf_relativeHlawka330Band0Box0431_2)
                    (.split 0 true
                      (.leaf leaf_relativeHlawka330Band0Box0431_3)
                      (.split 2 true
                        (.split 1 true
                          (.leaf leaf_relativeHlawka330Band0Box0431_4)
                          (.leaf leaf_relativeHlawka330Band0Box0431_5))
                        (.split 1 true
                          (.leaf leaf_relativeHlawka330Band0Box0431_6)
                          (.leaf leaf_relativeHlawka330Band0Box0431_7)))))))
              (.split 1 false
                (.leaf leaf_relativeHlawka330Band0Box0431_8)
                (.split 0 false
                  (.leaf leaf_relativeHlawka330Band0Box0431_9)
                  (.leaf leaf_relativeHlawka330Band0Box0431_10))))
            (.split 2 false
              (.split 2 false
                (.leaf leaf_relativeHlawka330Band0Box0431_11)
                (.split 0 true
                  (.leaf leaf_relativeHlawka330Band0Box0431_12)
                  (.leaf leaf_relativeHlawka330Band0Box0431_13)))
              (.leaf leaf_relativeHlawka330Band0Box0431_14)))
          (.leaf leaf_relativeHlawka330Band0Box0431_15))
        (.split 1 false
          (.split 2 false
            (.split 0 true
              (.leaf leaf_relativeHlawka330Band0Box0431_16)
              (.leaf leaf_relativeHlawka330Band0Box0431_17))
            (.leaf leaf_relativeHlawka330Band0Box0431_18))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band0Box0431_19)
            (.leaf leaf_relativeHlawka330Band0Box0431_20))))
      (.split 0 true
        (.leaf leaf_relativeHlawka330Band0Box0431_21)
        (.leaf leaf_relativeHlawka330Band0Box0431_22)))
    (.leaf leaf_relativeHlawka330Band0Box0431_23)

private def supportIndex_relativeHlawka330Band0Box0431 {n : ℕ} (start : ℕ) (h : start+n≤170)
    (j : Fin n) : Fin 170 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box0431_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0431.support (supportIndex_relativeHlawka330Band0Box0431 0 (by decide) j)).witness).Valid supportGridRelative1063d320n128 (1063/743:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0431_through128 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0431.support (supportIndex_relativeHlawka330Band0Box0431 64 (by decide) j)).witness).Valid supportGridRelative1063d320n128 (1063/743:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0431_through170 : ∀ j : Fin 42, ((model_relativeHlawka330Band0Box0431.support (supportIndex_relativeHlawka330Band0Box0431 128 (by decide) j)).witness).Valid supportGridRelative1063d320n128 (1063/743:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0431 : ∀ j, ((model_relativeHlawka330Band0Box0431.support j).witness).Valid supportGridRelative1063d320n128 (1063/743:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0431 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0431_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0431 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0431_through128 a
    rwa [hEq] at hValid
  by_cases ht170 : j.val<170
  · let a : Fin 42 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0431 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0431_through170 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box0431_0_valid : leaf_relativeHlawka330Band0Box0431_0.Valid model_relativeHlawka330Band0Box0431 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0431) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka330Band0Box0431_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0431_1_valid : leaf_relativeHlawka330Band0Box0431_1.Valid model_relativeHlawka330Band0Box0431 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0431) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band0Box0431_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0431_2_valid : leaf_relativeHlawka330Band0Box0431_2.Valid model_relativeHlawka330Band0Box0431 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0431) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false false) leaf_relativeHlawka330Band0Box0431_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0431_3_valid : leaf_relativeHlawka330Band0Box0431_3.Valid model_relativeHlawka330Band0Box0431 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0431) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false) leaf_relativeHlawka330Band0Box0431_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0431_4_valid : leaf_relativeHlawka330Band0Box0431_4.Valid model_relativeHlawka330Band0Box0431 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0431) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false) leaf_relativeHlawka330Band0Box0431_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0431_5_valid : leaf_relativeHlawka330Band0Box0431_5.Valid model_relativeHlawka330Band0Box0431 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0431) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka330Band0Box0431_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0431_6_valid : leaf_relativeHlawka330Band0Box0431_6.Valid model_relativeHlawka330Band0Box0431 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0431) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false) leaf_relativeHlawka330Band0Box0431_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0431_7_valid : leaf_relativeHlawka330Band0Box0431_7.Valid model_relativeHlawka330Band0Box0431 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0431) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true true) leaf_relativeHlawka330Band0Box0431_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0431_8_valid : leaf_relativeHlawka330Band0Box0431_8.Valid model_relativeHlawka330Band0Box0431 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0431) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka330Band0Box0431_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0431_9_valid : leaf_relativeHlawka330Band0Box0431_9.Valid model_relativeHlawka330Band0Box0431 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0431) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band0Box0431_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0431_10_valid : leaf_relativeHlawka330Band0Box0431_10.Valid model_relativeHlawka330Band0Box0431 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0431) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band0Box0431_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0431_11_valid : leaf_relativeHlawka330Band0Box0431_11.Valid model_relativeHlawka330Band0Box0431 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0431) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 2 false false) leaf_relativeHlawka330Band0Box0431_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0431_12_valid : leaf_relativeHlawka330Band0Box0431_12.Valid model_relativeHlawka330Band0Box0431 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0431) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka330Band0Box0431_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0431_13_valid : leaf_relativeHlawka330Band0Box0431_13.Valid model_relativeHlawka330Band0Box0431 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0431) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka330Band0Box0431_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0431_14_valid : leaf_relativeHlawka330Band0Box0431_14.Valid model_relativeHlawka330Band0Box0431 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0431) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band0Box0431_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0431_15_valid : leaf_relativeHlawka330Band0Box0431_15.Valid model_relativeHlawka330Band0Box0431 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0431) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true true) leaf_relativeHlawka330Band0Box0431_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0431_16_valid : leaf_relativeHlawka330Band0Box0431_16.Valid model_relativeHlawka330Band0Box0431 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0431) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka330Band0Box0431_16 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0431_17_valid : leaf_relativeHlawka330Band0Box0431_17.Valid model_relativeHlawka330Band0Box0431 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0431) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band0Box0431_17 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0431_18_valid : leaf_relativeHlawka330Band0Box0431_18.Valid model_relativeHlawka330Band0Box0431 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0431) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band0Box0431_18 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0431_19_valid : leaf_relativeHlawka330Band0Box0431_19.Valid model_relativeHlawka330Band0Box0431 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0431) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band0Box0431_19 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0431_20_valid : leaf_relativeHlawka330Band0Box0431_20.Valid model_relativeHlawka330Band0Box0431 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0431) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band0Box0431_20 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0431_21_valid : leaf_relativeHlawka330Band0Box0431_21.Valid model_relativeHlawka330Band0Box0431 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0431) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 true false) leaf_relativeHlawka330Band0Box0431_21 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0431_22_valid : leaf_relativeHlawka330Band0Box0431_22.Valid model_relativeHlawka330Band0Box0431 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0431) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka330Band0Box0431_22 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0431_23_valid : leaf_relativeHlawka330Band0Box0431_23.Valid model_relativeHlawka330Band0Box0431 ((tailRatioRanges (1/4:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0431) (R:=(tailRatioRanges (1/4:ℚ)).bisect 2 true true) leaf_relativeHlawka330Band0Box0431_23 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0431 : tree_relativeHlawka330Band0Box0431.Valid model_relativeHlawka330Band0Box0431 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0431_0_valid,⟨leaf_relativeHlawka330Band0Box0431_1_valid,⟨leaf_relativeHlawka330Band0Box0431_2_valid,⟨leaf_relativeHlawka330Band0Box0431_3_valid,⟨⟨leaf_relativeHlawka330Band0Box0431_4_valid,leaf_relativeHlawka330Band0Box0431_5_valid⟩,⟨leaf_relativeHlawka330Band0Box0431_6_valid,leaf_relativeHlawka330Band0Box0431_7_valid⟩⟩⟩⟩⟩⟩,⟨leaf_relativeHlawka330Band0Box0431_8_valid,⟨leaf_relativeHlawka330Band0Box0431_9_valid,leaf_relativeHlawka330Band0Box0431_10_valid⟩⟩⟩,⟨⟨leaf_relativeHlawka330Band0Box0431_11_valid,⟨leaf_relativeHlawka330Band0Box0431_12_valid,leaf_relativeHlawka330Band0Box0431_13_valid⟩⟩,leaf_relativeHlawka330Band0Box0431_14_valid⟩⟩,leaf_relativeHlawka330Band0Box0431_15_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band0Box0431_16_valid,leaf_relativeHlawka330Band0Box0431_17_valid⟩,leaf_relativeHlawka330Band0Box0431_18_valid⟩,⟨leaf_relativeHlawka330Band0Box0431_19_valid,leaf_relativeHlawka330Band0Box0431_20_valid⟩⟩⟩,⟨leaf_relativeHlawka330Band0Box0431_21_valid,leaf_relativeHlawka330Band0Box0431_22_valid⟩⟩,leaf_relativeHlawka330Band0Box0431_23_valid⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0431 (p : ℝ) (hpa : (531/160 : ℝ)≤p) (hpb : p≤(1063/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (234770611/194700000 : ℝ) (287042047/129800000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0431.orders model_relativeHlawka330Band0Box0431.signs := by
    simpa only [model_relativeHlawka330Band0Box0431,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0431.orders model_relativeHlawka330Band0Box0431.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0431.orders model_relativeHlawka330Band0Box0431.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0431.caps j).Valid (531/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0430_1_valid
    · exact cap_relativeHlawka330Band0Box0430_0_valid
    · exact cap_relativeHlawka330Band0Box0430_2_valid
    · exact cap_relativeHlawka330Band0Box0431_3_valid
    · exact cap_relativeHlawka330Band0Box0431_4_valid
    · exact cap_relativeHlawka330Band0Box0430_4_valid
    · exact cap_relativeHlawka330Band0Box0431_6_valid
    · exact cap_relativeHlawka330Band0Box0431_7_valid
    · exact cap_relativeHlawka330Band0Box0430_3_valid
    · exact cap_relativeHlawka330Band0Box0430_6_valid
    · exact cap_relativeHlawka330Band0Box0431_10_valid
    · exact cap_relativeHlawka330Band0Box0430_7_valid
    · exact cap_relativeHlawka330Band0Box0430_8_valid
    · exact cap_relativeHlawka330Band0Box0430_9_valid
  have hExtra : model_relativeHlawka330Band0Box0431.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0431.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0431,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0431.signs i (model_relativeHlawka330Band0Box0431.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0431 p (531/160 : ℝ) (1063/320:ℚ) (1063/743:ℚ) supportGridRelative1063d320n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative1063d320n128,support_relativeHlawka330Band0Box0431,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0431 valid_relativeHlawka330Band0Box0431
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (531/160 : ℝ)≤p) (hb : p≤(1063/320 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,1,0]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (234770611/194700000 : ℝ) (287042047/129800000 : ℝ) (22401/31250 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band0Box0430 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band0Box0431 p ha hb X h he ht

#print axioms solution
