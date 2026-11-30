-- Prove2me | solution 1 for Hlawka330.b0r71
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:36:55.455745+00:00
-- url     : https://prove2.me/submissions/5c4a9389-280a-414d-a5b2-b83a87afa522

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

def gridExponentsRelative1067d320n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10111778658959, 10111778658962), (10223929129816, 10223929129819), (10336449774956, 10336449774959),
  (10449338976444, 10449338976447), (10562595135642, 10562595135645), (10676216672830, 10676216672833), (10790202026850, 10790202026853),
  (10904549654746, 10904549654749), (11019258031420, 11019258031423), (11134325649300, 11134325649303), (11249751018008, 11249751018011),
  (11365532664045, 11365532664048), (11481669130477, 11481669130480), (11598158976637, 11598158976640), (11715000777826, 11715000777829),
  (11832193125027, 11832193125030), (11949734624625, 11949734624628), (12067623898132, 12067623898135), (12185859581921, 12185859581924),
  (12304440326966, 12304440326969), (12423364798587, 12423364798590), (12542631676203, 12542631676206), (12662239653089, 12662239653092),
  (12782187436140, 12782187436143), (12902473745642, 12902473745645), (13023097315042, 13023097315045), (13144056890734, 13144056890737),
  (13265351231839, 13265351231842), (13386979109997, 13386979110000), (13508939309160, 13508939309163), (13631230625396, 13631230625399),
  (13753851866686, 13753851866689), (13876801852738, 13876801852741), (14000079414796, 14000079414799), (14123683395458, 14123683395461),
  (14247612648496, 14247612648499), (14371866038683, 14371866038686), (14496442441615, 14496442441618), (14621340743552, 14621340743555),
  (14746559841246, 14746559841249), (14872098641785, 14872098641788), (14997956062432, 14997956062435), (15124131030473, 15124131030476),
  (15250622483066, 15250622483069), (15377429367093, 15377429367096), (15504550639014, 15504550639017), (15631985264728, 15631985264731),
  (15759732219430, 15759732219433), (15887790487481, 15887790487484), (16016159062268, 16016159062271), (16144836946077, 16144836946080),
  (16273823149967, 16273823149970), (16403116693639, 16403116693642), (16532716605318, 16532716605321), (16662621921630, 16662621921633),
  (16792831687485, 16792831687488), (16923344955959, 16923344955962), (17054160788183, 17054160788186), (17185278253230, 17185278253233),
  (17316696428006, 17316696428009), (17448414397142, 17448414397145), (17580431252891, 17580431252894), (17712746095022, 17712746095025),
  (17845358030720, 17845358030723), (17978266174487, 17978266174490), (18111469648042, 18111469648045), (18244967580230, 18244967580233),
  (18378759106923, 18378759106926), (18512843370929, 18512843370932), (18647219521904, 18647219521907), (18781886716259, 18781886716262),
  (18916844117077, 18916844117080), (19052090894023, 19052090894026), (19187626223260, 19187626223263), (19323449287372, 19323449287375),
  (19459559275273, 19459559275276), (19595955382137, 19595955382140), (19732636809311, 19732636809314), (19869602764242, 19869602764245),
  (20006852460404, 20006852460407), (20144385117216, 20144385117219), (20282199959975, 20282199959978), (20420296219782, 20420296219785),
  (20558673133469, 20558673133472), (20697329943533, 20697329943536), (20836265898066, 20836265898069), (20975480250687, 20975480250690),
  (21114972260477, 21114972260480), (21254741191912, 21254741191915), (21394786314803, 21394786314806), (21535106904227, 21535106904230),
  (21675702240471, 21675702240474), (21816571608968, 21816571608971), (21957714300237, 21957714300240), (22099129609824, 22099129609827),
  (22240816838246, 22240816838249), (22382775290932, 22382775290935), (22525004278167, 22525004278170), (22667503115036, 22667503115039),
  (22810271121373, 22810271121376), (22953307621702, 22953307621705), (23096611945189, 23096611945192), (23240183425588, 23240183425591),
  (23384021401189, 23384021401192), (23528125214770, 23528125214773), (23672494213546, 23672494213549), (23817127749119, 23817127749122),
  (23962025177434, 23962025177437), (24107185858727, 24107185858730), (24252609157479, 24252609157482), (24398294442376, 24398294442379),
  (24544241086254, 24544241086257), (24690448466063, 24690448466066), (24836915962818, 24836915962821), (24983642961559, 24983642961562),
  (25130628851305, 25130628851308), (25277873025016, 25277873025019), (25425374879547, 25425374879550), (25573133815612, 25573133815615),
  (25721149237741, 25721149237744), (25869420554239, 25869420554242), (26017947177150, 26017947177153), (26166728522220, 26166728522223),
  (26315764008852, 26315764008855), (26465053060076, 26465053060079), (26614595102507, 26614595102510), (26764389566314, 26764389566317),
  (26914435885178, 26914435885181)
]

def supportGridRelative1067d320n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative1067d320n128[i.val]!⟩

theorem supportGridValidRelative1067d320n128 : supportGridRelative1067d320n128.Valid (1067/747:ℚ) (1067/747:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (533/160 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (462609059249/2000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1593712553373/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (2462609059249/2000000000000 : ℝ) ^ (533/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2462609059249/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(533/160:ℚ)) ⟨2462609059249, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6953378924809/5000000000000 : ℝ) ^ (533/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6953378924809/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(533/160:ℚ)) ⟨6953378924809, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (533/160 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(54580763/45100000:ℚ),(2582966289/1172600000:ℚ),(22401/31250:ℚ),(462609059249/2000000000000:ℚ),(1593712553373/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band0Box0710_0 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(46803/100000000:ℚ),(235459/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0710_0_valid : cap_relativeHlawka330Band0Box0710_0.Valid (533/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0710_0) (p:=(533/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9808023119/10000000000000:ℚ)⟩,⟨(194897067/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(194897067/2000000000000:ℚ),(9808023119/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0710_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(235459/100000000:ℚ),(235459/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0710_1_valid : cap_relativeHlawka330Band0Box0710_1.Valid (533/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0710_1) (p:=(533/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9808023119/10000000000000:ℚ)⟩,⟨(9808023119/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9808023119/10000000000000:ℚ),(9808023119/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0710_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(249941044993/250000000000:ℚ),(84823/20000000:ℚ),(235443/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0710_2_valid : cap_relativeHlawka330Band0Box0710_2.Valid (533/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0710_2) (p:=(533/160:ℚ)) (caps:=![⟨(194897067/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(194897067/2000000000000:ℚ),(9808023119/10000000000000:ℚ)⟩,⟨(9808023119/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9808023119/10000000000000:ℚ),(9808023119/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0710_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4988177469591/5000000000000:ℚ),(117649/50000000:ℚ),(265883/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0710_3_valid : cap_relativeHlawka330Band0Box0710_3.Valid (533/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0710_3) (p:=(533/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(9808023119/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(98716023771/10000000000000:ℚ)⟩,⟨(9808023119/10000000000000:ℚ),(9808023119/10000000000000:ℚ)⟩,⟨(9808023119/10000000000000:ℚ),(98716023771/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0710_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4988177469591/5000000000000:ℚ),(265883/12500000:ℚ),(117649/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0710_4_valid : cap_relativeHlawka330Band0Box0710_4.Valid (533/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0710_4) (p:=(533/160:ℚ)) (caps:=![⟨(9808023119/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9808023119/10000000000000:ℚ),(9808023119/10000000000000:ℚ)⟩,⟨(98716023771/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(98716023771/10000000000000:ℚ),(9808023119/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0710_5 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(235459/100000000:ℚ),(590631/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0710_5_valid : cap_relativeHlawka330Band0Box0710_5.Valid (533/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0710_5) (p:=(533/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(98716023771/10000000000000:ℚ)⟩,⟨(9808023119/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9808023119/10000000000000:ℚ),(98716023771/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0710_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(590631/50000000:ℚ),(235459/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0710_6_valid : cap_relativeHlawka330Band0Box0710_6.Valid (533/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0710_6) (p:=(533/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9808023119/10000000000000:ℚ)⟩,⟨(98716023771/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(98716023771/10000000000000:ℚ),(9808023119/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0710_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9976354947611/10000000000000:ℚ),(265883/12500000:ℚ),(236091/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0710_7_valid : cap_relativeHlawka330Band0Box0710_7.Valid (533/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0710_7) (p:=(533/160:ℚ)) (caps:=![⟨(9808023119/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9808023119/10000000000000:ℚ),(98716023771/10000000000000:ℚ)⟩,⟨(98716023771/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(98716023771/10000000000000:ℚ),(98716023771/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0710_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9976354947611/10000000000000:ℚ),(236091/20000000:ℚ),(265883/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0710_8_valid : cap_relativeHlawka330Band0Box0710_8.Valid (533/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0710_8) (p:=(533/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(9808023119/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(98716023771/10000000000000:ℚ)⟩,⟨(98716023771/10000000000000:ℚ),(9808023119/10000000000000:ℚ)⟩,⟨(98716023771/10000000000000:ℚ),(98716023771/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0710_9 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(590631/50000000:ℚ),(590631/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0710_9_valid : cap_relativeHlawka330Band0Box0710_9.Valid (533/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0710_9) (p:=(533/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(98716023771/10000000000000:ℚ)⟩,⟨(98716023771/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(98716023771/10000000000000:ℚ),(98716023771/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band0Box0710 : ChartReplay 128 75 10 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative1067d320n128 (by decide) (1067/747:ℚ) 1176740520873103915120411760751562027308289870501957489496605041131796104669112292889412612140489528717348388182135859698485720086708837396962466320793283038473719941466990504599255833964866842708494663485991443563809717836783520150635900059189469033783424284857046069752416260283751928529717860197750017820605415698290677137009328422503084755574919345843030487051084101317993476758837109198898333689217048654902176195518478044382952839963381482937083329402606911092100876411372304544468976832181773315294896551003918190654881387951848733393286507915604215599317566391316119337109949173625076327972371379807221329444480434750788782169669709829449702528612135115530779077311869265015374188893673597496404500100324468086585166112326994303015685728363740103052618041075357978957249988630383065502670011274150423109723715545536712835180643279802675733007757946369234524408358922910525198492625199403017156009204119245053282287081596422844283800756625258581788855829707139520784689424353786048556924622621929224868105202147506808537039273945595263063489049375766592242417023506915099290125092576447052090580774143883120460943607309544651603555098970212952580022058903245955439651681238510101229327182372964637687478433727694103609725084865514054013460233893612067631504967474261743760833635493410983810630452173640498954777558826706965337116537922876850089431496581407526658089460321813633873121703581593794361921233462322324959032594404124714287549952369723791374785004788500972025064330763168801592668744288166500665964643497139625746940454559964514958671162859447766359462497267367157786977975998733254674581490662350540688655385262103684250334024692939816563593384035862305178185614959995684863297379118384423937779840258759278378919313942699598698400092886052966286501196056328311137107632117974235267463913863535692008130255386489355261986863053608021726169531310304099132151559460042389284454756104273251236374800994399636733039718214070934 j.val
  caps := ![cap_relativeHlawka330Band0Box0710_0,cap_relativeHlawka330Band0Box0710_1,cap_relativeHlawka330Band0Box0710_2,cap_relativeHlawka330Band0Box0710_3,cap_relativeHlawka330Band0Box0710_4,cap_relativeHlawka330Band0Box0710_5,cap_relativeHlawka330Band0Box0710_6,cap_relativeHlawka330Band0Box0710_7,cap_relativeHlawka330Band0Box0710_8,cap_relativeHlawka330Band0Box0710_9]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0710_0 : ReplayLeaf 75 10 := (decodeReplayLeaf 16 3699587515986264829051649117546964789059807970169563988346601702756579423953537703270018297130955824581948568825403660388930941315920023191714044362485322090899276182250155571848044267635017314366145377460748164549322466763775162400441964489191553 (-480434912235597046086609/112750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0710_1 : ReplayLeaf 75 10 := (decodeReplayLeaf 16 3699523518675867833939897573996088719359206433334228184808050993926087932274416071717540121207106741598622456925777713347090486794745719455127120977357341266701128500870183913322697066071883309548732356213237434248259581434843050555009711651746050 (-960853209038146703011089/225500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0710_2 : ReplayLeaf 75 10 := (decodeReplayLeaf 16 3699724054000550311426043186081211738891662940243434919663994709451000966380712584286722339175381690181772390559324312377816451153928779004343473904561353173150717282153090703448779848419538543760183436231355743520433522610077571234260126987514114 (-960905295896981598760569/225500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0710_3 : ReplayLeaf 75 10 := (decodeReplayLeaf 16 3693270796516885400399549492684982604154304119370128083482743528257397469315115865586238997913098814252406574680592352979546970637747229133113884995975949456726496936213510186935675745221255122451954150596013149667547578176112747100301167233396993 (-29975913233527670485533/7046875000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0710_4 : ReplayLeaf 75 10 := (decodeReplayLeaf 16 3699702669469888469439460044305015530451947978293782078360103614983430764334457899778018371317161027622737319068917190890592217994969662980049300267230918223500406199137794948933632302522212972692534394475564541720901533215612399675907888852562177 (-960899738194495360725447/225500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0710_5 : ReplayLeaf 75 10 := (decodeReplayLeaf 16 3698561813875512887567713473976103274222084269887255697420633969477506757668390557305021466059826157364370012899029727150382021567296733073703637769308574179755826329829351768010645976853771264618727217532587391026927315281055178024605567691026562 (-30018857202263469591783/7046875000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0710_6 : ReplayLeaf 75 10 := (decodeReplayLeaf 16 3699177589380230517117883233770417609695263272425898917688316518214968249240812006769732676106918719071015732104481138622040311966240780773537135743670295706099495624525674383293248415949288012078174623019298690055038287539604594071004374369104133 (-960763361670077695789317/225500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0710_7 : ReplayLeaf 75 10 := (decodeReplayLeaf 16 3698598175391717788399304950195640659502384166357547099272801020471112102378754014855664635815815912815321472750358489583431375753460850029117197586429945166941419007248628820456059963140650006701824798489059802051252549499788043257862078348456197 (-240153219615694431194427/56375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0710_8 : ReplayLeaf 75 10 := (decodeReplayLeaf 16 3698786077954681222656280797194283189340229780965904665837503882901605534086590713623339174974044115258340441383976989285691886982322156785971600295202153787749095847804609360604770133609716497706542472282022669076511431726732586374824824320696448 (-480330837253816736436609/112750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0710_9 : ReplayLeaf 75 10 := (decodeReplayLeaf 16 3695455092182281048263881615195448576606558511931340464548394800794426153262529293169900388759631545588062290982284573362030998129070455130019645365487177609422564160714145875785846866943603309577163477219815096696333800936429882818565417416388736 (-479898273295935832795773/112750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0710_10 : ReplayLeaf 75 10 := (decodeReplayLeaf 16 3698383809146473101538243800096842005590335070197161792738879622129385715564180430299976881638350045037440346923041927792131590738608960769665307457064899419202877736131487797886902903617269617094856443118440747483066454092721777099671940013641856 (-960557210528895962325447/225500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0710_11 : ReplayLeaf 75 10 := (decodeReplayLeaf 16 3699092337773829408766514966362816709086530343626571964207491683473404016405080871525252186222568332959797992849957584303293592360515841719594477590692849566552734106087429872016818229702969137659768260804162975577046667524483602436532035862786176 (-960741207577874769243807/225500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0710_12 : ReplayLeaf 75 10 := (decodeReplayLeaf 16 3696147028914349980486047800371525151594784840250924675397252517365598802089250688778465647983813873241588419806027278229084846205328000181879183788836120661006675167814608423620607777771745415914058224000282542345303883646699116513678630877773952 (-479988137223832957866099/112750000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0710 : ChartTree 75 10 :=
  .split 0 false
    (.split 1 true
      (.split 2 false
        (.split 0 true
          (.split 1 false
            (.split 2 true
              (.split 0 false
                (.leaf leaf_relativeHlawka330Band0Box0710_0)
                (.split 1 false
                  (.leaf leaf_relativeHlawka330Band0Box0710_1)
                  (.leaf leaf_relativeHlawka330Band0Box0710_2)))
              (.leaf leaf_relativeHlawka330Band0Box0710_3))
            (.leaf leaf_relativeHlawka330Band0Box0710_4))
          (.leaf leaf_relativeHlawka330Band0Box0710_5))
        (.leaf leaf_relativeHlawka330Band0Box0710_6))
      (.leaf leaf_relativeHlawka330Band0Box0710_7))
    (.split 1 true
      (.split 2 false
        (.split 1 false
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band0Box0710_8)
            (.leaf leaf_relativeHlawka330Band0Box0710_9))
          (.leaf leaf_relativeHlawka330Band0Box0710_10))
        (.leaf leaf_relativeHlawka330Band0Box0710_11))
      (.leaf leaf_relativeHlawka330Band0Box0710_12))

private def supportIndex_relativeHlawka330Band0Box0710 {n : ℕ} (start : ℕ) (h : start+n≤75)
    (j : Fin n) : Fin 75 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box0710_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0710.support (supportIndex_relativeHlawka330Band0Box0710 0 (by decide) j)).witness).Valid supportGridRelative1067d320n128 (1067/747:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0710_through75 : ∀ j : Fin 11, ((model_relativeHlawka330Band0Box0710.support (supportIndex_relativeHlawka330Band0Box0710 64 (by decide) j)).witness).Valid supportGridRelative1067d320n128 (1067/747:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0710 : ∀ j, ((model_relativeHlawka330Band0Box0710.support j).witness).Valid supportGridRelative1067d320n128 (1067/747:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0710 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0710_through64 a
    rwa [hEq] at hValid
  by_cases ht75 : j.val<75
  · let a : Fin 11 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0710 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0710_through75 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box0710_0_valid : leaf_relativeHlawka330Band0Box0710_0.Valid model_relativeHlawka330Band0Box0710 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0710) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false) leaf_relativeHlawka330Band0Box0710_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0710_1_valid : leaf_relativeHlawka330Band0Box0710_1.Valid model_relativeHlawka330Band0Box0710 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0710) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 false false) leaf_relativeHlawka330Band0Box0710_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0710_2_valid : leaf_relativeHlawka330Band0Box0710_2.Valid model_relativeHlawka330Band0Box0710 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0710) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 false true) leaf_relativeHlawka330Band0Box0710_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0710_3_valid : leaf_relativeHlawka330Band0Box0710_3.Valid model_relativeHlawka330Band0Box0710 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0710) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka330Band0Box0710_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0710_4_valid : leaf_relativeHlawka330Band0Box0710_4.Valid model_relativeHlawka330Band0Box0710 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0710) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band0Box0710_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0710_5_valid : leaf_relativeHlawka330Band0Box0710_5.Valid model_relativeHlawka330Band0Box0710 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0710) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band0Box0710_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0710_6_valid : leaf_relativeHlawka330Band0Box0710_6.Valid model_relativeHlawka330Band0Box0710 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0710) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band0Box0710_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0710_7_valid : leaf_relativeHlawka330Band0Box0710_7.Valid model_relativeHlawka330Band0Box0710 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0710) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka330Band0Box0710_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0710_8_valid : leaf_relativeHlawka330Band0Box0710_8.Valid model_relativeHlawka330Band0Box0710 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0710) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false) leaf_relativeHlawka330Band0Box0710_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0710_9_valid : leaf_relativeHlawka330Band0Box0710_9.Valid model_relativeHlawka330Band0Box0710 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0710) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka330Band0Box0710_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0710_10_valid : leaf_relativeHlawka330Band0Box0710_10.Valid model_relativeHlawka330Band0Box0710 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0710) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band0Box0710_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0710_11_valid : leaf_relativeHlawka330Band0Box0710_11.Valid model_relativeHlawka330Band0Box0710 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0710) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band0Box0710_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0710_12_valid : leaf_relativeHlawka330Band0Box0710_12.Valid model_relativeHlawka330Band0Box0710 (((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0710) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka330Band0Box0710_12 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0710 : tree_relativeHlawka330Band0Box0710.Valid model_relativeHlawka330Band0Box0710 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0710_0_valid,⟨leaf_relativeHlawka330Band0Box0710_1_valid,leaf_relativeHlawka330Band0Box0710_2_valid⟩⟩,leaf_relativeHlawka330Band0Box0710_3_valid⟩,leaf_relativeHlawka330Band0Box0710_4_valid⟩,leaf_relativeHlawka330Band0Box0710_5_valid⟩,leaf_relativeHlawka330Band0Box0710_6_valid⟩,leaf_relativeHlawka330Band0Box0710_7_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0710_8_valid,leaf_relativeHlawka330Band0Box0710_9_valid⟩,leaf_relativeHlawka330Band0Box0710_10_valid⟩,leaf_relativeHlawka330Band0Box0710_11_valid⟩,leaf_relativeHlawka330Band0Box0710_12_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0710 (p : ℝ) (hpa : (533/160 : ℝ)≤p) (hpb : p≤(1067/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (54580763/45100000 : ℝ) (2582966289/1172600000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0710.orders model_relativeHlawka330Band0Box0710.signs := by
    simpa only [model_relativeHlawka330Band0Box0710,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0710.orders model_relativeHlawka330Band0Box0710.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0710.orders model_relativeHlawka330Band0Box0710.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0710.caps j).Valid (533/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0710_0_valid
    · exact cap_relativeHlawka330Band0Box0710_1_valid
    · exact cap_relativeHlawka330Band0Box0710_2_valid
    · exact cap_relativeHlawka330Band0Box0710_3_valid
    · exact cap_relativeHlawka330Band0Box0710_4_valid
    · exact cap_relativeHlawka330Band0Box0710_5_valid
    · exact cap_relativeHlawka330Band0Box0710_6_valid
    · exact cap_relativeHlawka330Band0Box0710_7_valid
    · exact cap_relativeHlawka330Band0Box0710_8_valid
    · exact cap_relativeHlawka330Band0Box0710_9_valid
  have hExtra : model_relativeHlawka330Band0Box0710.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0710.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0710,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0710.signs i (model_relativeHlawka330Band0Box0710.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0710 p (533/160 : ℝ) (1067/320:ℚ) (1067/747:ℚ) supportGridRelative1067d320n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative1067d320n128,support_relativeHlawka330Band0Box0710,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0710 valid_relativeHlawka330Band0Box0710
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (533/160 : ℝ)≤p) (hb : p≤(1067/320 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (54580763/45100000 : ℝ) (2582966289/1172600000 : ℝ) (22401/31250 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band0Box0710 p ha hb X h he ht

#print axioms solution
