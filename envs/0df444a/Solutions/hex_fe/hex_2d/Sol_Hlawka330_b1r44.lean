-- Prove2me | solution 1 for Hlawka330.b1r44
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:41:30.86213+00:00
-- url     : https://prove2.me/submissions/89fbff5d-3847-4e5c-af27-ee1104741dfc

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

def gridExponentsRelative27d8n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10111202060639, 10111202060642), (10222767677772, 10222767677775), (10334695229665, 10334695229668),
  (10446983114162, 10446983114165), (10559629748302, 10559629748305), (10672633567948, 10672633567951), (10785993027425, 10785993027428),
  (10899706599161, 10899706599164), (11013772773350, 11013772773353), (11128190057612, 11128190057615), (11242956976671, 11242956976674),
  (11358072072033, 11358072072036), (11473533901679, 11473533901682), (11589341039764, 11589341039767), (11705492076319, 11705492076322),
  (11821985616969, 11821985616972), (11938820282648, 11938820282651), (12055994709334, 12055994709337), (12173507547772, 12173507547775),
  (12291357463227, 12291357463230), (12409543135219, 12409543135222), (12528063257285, 12528063257288), (12646916536731, 12646916536734),
  (12766101694402, 12766101694405), (12885617464448, 12885617464451), (13005462594100, 13005462594103), (13125635843453, 13125635843456),
  (13246135985249, 13246135985252), (13366961804670, 13366961804673), (13488112099129, 13488112099132), (13609585678077, 13609585678080),
  (13731381362802, 13731381362805), (13853497986239, 13853497986242), (13975934392784, 13975934392787), (14098689438111, 14098689438114),
  (14221761988995, 14221761988998), (14345150923133, 14345150923136), (14468855128978, 14468855128981), (14592873505568, 14592873505571),
  (14717204962364, 14717204962367), (14841848419090, 14841848419093), (14966802805575, 14966802805578), (15092067061600, 15092067061603),
  (15217640136749, 15217640136752), (15343520990260, 15343520990263), (15469708590881, 15469708590884), (15596201916730, 15596201916733),
  (15722999955157, 15722999955160), (15850101702607, 15850101702610), (15977506164489, 15977506164492), (16105212355044, 16105212355047),
  (16233219297218, 16233219297221), (16361526022541, 16361526022544), (16490131570998, 16490131571001), (16619034990914, 16619034990917),
  (16748235338835, 16748235338838), (16877731679411, 16877731679414), (17007523085287, 17007523085290), (17137608636986, 17137608636989),
  (17267987422805, 17267987422808), (17398658538707, 17398658538710), (17529621088217, 17529621088220), (17660874182317, 17660874182320),
  (17792416939346, 17792416939349), (17924248484902, 17924248484905), (18056367951745, 18056367951748), (18188774479702, 18188774479705),
  (18321467215570, 18321467215573), (18454445313029, 18454445313032), (18587707932549, 18587707932552), (18721254241302, 18721254241305),
  (18855083413074, 18855083413077), (18989194628182, 18989194628185), (19123587073388, 19123587073391), (19258259941819, 19258259941822),
  (19393212432883, 19393212432886), (19528443752191, 19528443752194), (19663953111480, 19663953111483), (19799739728534, 19799739728537),
  (19935802827110, 19935802827113), (20072141636864, 20072141636867), (20208755393277, 20208755393280), (20345643337586, 20345643337589),
  (20482804716708, 20482804716711), (20620238783178, 20620238783181), (20757944795076, 20757944795079), (20895922015962, 20895922015965),
  (21034169714808, 21034169714811), (21172687165938, 21172687165941), (21311473648960, 21311473648963), (21450528448704, 21450528448707),
  (21589850855161, 21589850855164), (21729440163425, 21729440163428), (21869295673630, 21869295673633), (22009416690890, 22009416690893),
  (22149802525249, 22149802525252), (22290452491613, 22290452491616), (22431365909706, 22431365909709), (22572542104005, 22572542104008),
  (22713980403692, 22713980403695), (22855680142598, 22855680142601), (22997640659153, 22997640659156), (23139861296332, 23139861296335),
  (23282341401604, 23282341401607), (23425080326885, 23425080326888), (23568077428485, 23568077428488), (23711332067064, 23711332067067),
  (23854843607577, 23854843607580), (23998611419237, 23998611419240), (24142634875459, 24142634875462), (24286913353822, 24286913353825),
  (24431446236017, 24431446236020), (24576232907809, 24576232907812), (24721272758990, 24721272758993), (24866565183338, 24866565183341),
  (25012109578571, 25012109578574), (25157905346310, 25157905346313), (25303951892036, 25303951892039), (25450248625047, 25450248625050),
  (25596794958422, 25596794958425), (25743590308980, 25743590308983), (25890634097239, 25890634097242), (26037925747384, 26037925747387),
  (26185464687222, 26185464687225), (26333250348149, 26333250348152), (26481282165114, 26481282165117), (26629559576579, 26629559576582),
  (26778082024488, 26778082024491)
]

def supportGridRelative27d8n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative27d8n128[i.val]!⟩

theorem supportGridValidRelative27d8n128 : supportGridRelative27d8n128.Valid (27/19:ℚ) (27/19:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (1079/320 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2282216159593/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1569394612091/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12282216159593/10000000000000 : ℝ) ^ (1079/320 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12282216159593/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(1079/320:ℚ)) ⟨12282216159593, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (3462902692921/2500000000000 : ℝ) ^ (1079/320 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3462902692921/2500000000000:ℚ)) (y:=(3:ℚ)) (p:=(1079/320:ℚ)) ⟨3462902692921, 2500000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (1079/320 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(553577437/451831250:ℚ),(19621849989/9036625000:ℚ),(720403/1000000:ℚ),(2282216159593/10000000000000:ℚ),(1569394612091/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band1Box0440_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(26723/12500000:ℚ),(26723/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0440_0_valid : cap_relativeHlawka330Band1Box0440_0.Valid (1079/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0440_0) (p:=(1079/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2253374933/2500000000000:ℚ)⟩,⟨(2253374933/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2253374933/2500000000000:ℚ),(2253374933/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0440_1 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20657/50000000:ℚ),(26723/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0440_1_valid : cap_relativeHlawka330Band1Box0440_1.Valid (1079/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0440_1) (p:=(1079/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2253374933/2500000000000:ℚ)⟩,⟨(870678727/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(870678727/10000000000000:ℚ),(2253374933/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0440_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9997844128703/10000000000000:ℚ),(193127/50000000:ℚ),(21377/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0440_2_valid : cap_relativeHlawka330Band1Box0440_2.Valid (1079/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0440_2) (p:=(1079/320:ℚ)) (caps:=![⟨(870678727/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(870678727/10000000000000:ℚ),(2253374933/2500000000000:ℚ)⟩,⟨(2253374933/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2253374933/2500000000000:ℚ),(2253374933/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0440_3 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(999784412307/1000000000000:ℚ),(193127/50000000:ℚ),(41311/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0440_3_valid : cap_relativeHlawka330Band1Box0440_3.Valid (1079/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0440_3) (p:=(1079/320:ℚ)) (caps:=![⟨(870678727/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(870678727/10000000000000:ℚ),(870678727/10000000000000:ℚ)⟩,⟨(2253374933/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2253374933/2500000000000:ℚ),(870678727/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0440_4 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(249892213233/250000000000:ℚ),(38623/10000000:ℚ),(38623/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0440_4_valid : cap_relativeHlawka330Band1Box0440_4.Valid (1079/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0440_4) (p:=(1079/320:ℚ)) (caps:=![⟨(870678727/10000000000000:ℚ),(870678727/10000000000000:ℚ)⟩,⟨(870678727/10000000000000:ℚ),(2253374933/2500000000000:ℚ)⟩,⟨(2253374933/2500000000000:ℚ),(870678727/10000000000000:ℚ)⟩,⟨(2253374933/2500000000000:ℚ),(2253374933/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0440_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(77951264431/78125000000:ℚ),(498209/25000000:ℚ),(13353/6250000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0440_5_valid : cap_relativeHlawka330Band1Box0440_5.Valid (1079/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0440_5) (p:=(1079/320:ℚ)) (caps:=![⟨(2253374933/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2253374933/2500000000000:ℚ),(2253374933/2500000000000:ℚ)⟩,⟨(9331016701/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9331016701/1000000000000:ℚ),(2253374933/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0440_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(110331/10000000:ℚ),(26723/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0440_6_valid : cap_relativeHlawka330Band1Box0440_6.Valid (1079/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0440_6) (p:=(1079/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2253374933/2500000000000:ℚ)⟩,⟨(9331016701/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9331016701/1000000000000:ℚ),(2253374933/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0440_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9977761844719/10000000000000:ℚ),(551307/50000000:ℚ),(498209/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0440_7_valid : cap_relativeHlawka330Band1Box0440_7.Valid (1079/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0440_7) (p:=(1079/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(2253374933/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9331016701/1000000000000:ℚ)⟩,⟨(9331016701/1000000000000:ℚ),(2253374933/2500000000000:ℚ)⟩,⟨(9331016701/1000000000000:ℚ),(9331016701/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0440_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(110331/10000000:ℚ),(110331/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0440_8_valid : cap_relativeHlawka330Band1Box0440_8.Valid (1079/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0440_8) (p:=(1079/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9331016701/1000000000000:ℚ)⟩,⟨(9331016701/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9331016701/1000000000000:ℚ),(9331016701/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0440 : ChartReplay 128 112 9 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative27d8n128 (by decide) (27/19:ℚ) 17817886802207031050738531900766205035623796272022078214332143970072578360728170774174723249374350717833874962291580586108053060579130949883833368549158532914456797374777082924991125575129668488943624013196899545975004630228206896354811720956500048644846075448957322827352145433888925872447258332851816505746953065226408095253606834864664934335428965057494366217912666285842360812291145347858369650643039312516981741885633438337315137979941103005736994454377866744092985864313068759819765348733899678513926280575419821344324910532733175444802576163402296684158160834931656696301427476344567787525763421584995618122532751865787782847833592825322112961389444956248533251736108786544475791497550322123226638992068284299141999884746907667963067631598552638930062208129797823834028657485015951392383253454414855504305148505567270420961140580911925340276494206652546830845375672188347316785977543266345035296390824769227307978023028300466027044850756880015377309173983981671332373523945755635566802548006925394595306492390252840252854530698319697610565388786717420444915418790844946862220278343712193833188917529880714686992517551169266353857064476882009866340888502523441506563964070797803745693850121168680003885757335850138444395329674126225144434300105875538289417443186287784880184346431275010315737347096729108318457286538829854882123175304375013369008146711801956340836900552833130578810536859798672306819927857853459166444132684926973659834041080595022508295133656487448799105083726642431665584083646998491353711229708996430162465279088188629153800632564968616177552008073497083013549667481197441026344683247017039131834004222441378925002861260089957446303933570299063019911445726640994663904699075613008347230106640609195952280376749561398723776709340296151817125288103301239832617554983018284940430129175756060164099962306047055760856483469504373388123133366313366054995508037570991949619467373728951043555997262604370325297877744116410785382068583944097641572953907852791055721441062482293031536198869178605402256971633141623673938176417498720299734131318403726108133659479962966168539397481936318070444616027399588148388648709494790554173249085742324653766895057006404629263092848346375379635945319630040163318253783698886595623699080399227026344125640426537026575211861410768151264824390085382427446710643857011590932997111621873550421309902103157408390467244203081302107862961410329709220024840165562078989250237498378010073634130809820303378532972337142485432350387689049066621968882443013315780636626529915785818173332809243565266449201202099803611165044760913378380672480817786315610780911738741333317551300218994706776471857848667961339625872856057823374166715355884124879979408676969889218860980403160673424230532988246185132869812006978563705953627618528299564036015649137216106106083925522932773274254645615172274033643800508431048550969033451319541709990792872983147123000159315987951 j.val
  caps := ![cap_relativeHlawka330Band1Box0440_0,cap_relativeHlawka330Band1Box0440_1,cap_relativeHlawka330Band1Box0440_2,cap_relativeHlawka330Band1Box0440_3,cap_relativeHlawka330Band1Box0440_4,cap_relativeHlawka330Band1Box0440_5,cap_relativeHlawka330Band1Box0440_6,cap_relativeHlawka330Band1Box0440_7,cap_relativeHlawka330Band1Box0440_8]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0440_0 : ReplayLeaf 112 9 := (decodeReplayLeaf 16 3777068359021240076046553142336401156577107583651990331586702307520952807423754629291847933464680812157980047372156513145917668459570840543064240513993612849538900050383309330796313576751444285175506603467908549474015322196425326836665772184834304 (-1257985960566562317453087/289172000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0440_1 : ReplayLeaf 112 9 := (decodeReplayLeaf 16 3776959326566489650034719488253528849769889573202002901228584760623255376572838461720959940607259257843780072751236277561167038681282255869656295038041010831609752037745762133755803136018774624679868886090889574110895066620164239158725642314715392 (-251589924924864790853409/57834400000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0440_2 : ReplayLeaf 112 9 := (decodeReplayLeaf 16 3777377041205006047239609999530873071987851650756871595867791062753011827272320096356985941418126892348965191339509044236189219933052604840760771211466091069798657282881624943428490668051568165827128645638469686640119943926410449024872978630324353 (-1258088777043356561002203/289172000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0440_3 : ReplayLeaf 112 9 := (decodeReplayLeaf 16 3777382380825938147591152190403720957713005953795374772040849755528023642407328923816138323544226725679467244133752161692750260015664911290536100836231266009007939959857699222584601323530034091592989622044754856517187003251554627503789942198558851 (-314522637894889714753251/72293000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0440_4 : ReplayLeaf 112 9 := (decodeReplayLeaf 16 3777686192233536083289110781192265666087272354550426707549132382137095747968874957185412743669221665106911032762360958133991147184951073114681202992587614178071334446552173836610185977779987949461070566740073512727589123874190521391931449110040836 (-1258191732953088353360613/289172000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0440_5 : ReplayLeaf 112 9 := (decodeReplayLeaf 16 3777580676114522593426510562830985931375558120357437716042535067966143522730510050475703675438865014576832355883547601583346910508704388572244083777499247564976368288377253467373453304841525887304763563544692772858556587101247754505420724230295808 (-629078292566045697708429/144586000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0440_6 : ReplayLeaf 112 9 := (decodeReplayLeaf 16 3777547440230083681121547919185289204597825757746104406714158728887106954818429924324208015496570891591378518161543407947626067930452167770592355612154217904444662035014115820914724340729170371478974315190045391102133505280890269257454053476405504 (-629072754035981187712629/144586000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0440_7 : ReplayLeaf 112 9 := (decodeReplayLeaf 16 3777345602558831583463265984965358011872098858960917764250632197973007759056600372053393094983598478435702789817098426136333662554206758516749717896900070554450227644785016906623174121554607636583674740792793018797597865464829894331647648181129472 (-1258078265256735344657973/289172000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0440_8 : ReplayLeaf 112 9 := (decodeReplayLeaf 16 3776439247487656516658954061177386971518847432146452721050833870218469604870012412687305496437134276675520383253773928572318403780716555756759121839059557911045473694017479633257044367477276525600360451974055226891964851030044190742846359320453248 (-125777644935203671425393/28917200000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0440_9 : ReplayLeaf 112 9 := (decodeReplayLeaf 16 3776020543065747870736505286358108184896276771923905657749764976881634144318345702076423827469534173792436641953855571079042045245231230721942565673270409418736998044352845213251437130735719123035285059392585798255613659122710109408030364557947008 (-1257636946862266912959573/289172000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0440_10 : ReplayLeaf 112 9 := (decodeReplayLeaf 16 3777604144399694564718979384268586417979551477691418662589021216288315416871264884097404073976284553218728575825102518672215167747594848128723682097768347777359444763709198542218250049517973837305099003658154438212670481023601454450507695265230976 (-1258164384670142147569173/289172000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0440_11 : ReplayLeaf 112 9 := (decodeReplayLeaf 16 3777231022107697961064017129940774483011657670147860521084335240059875847060906544928792295434259831021728463401570936343117025927078801214703652974062510506034667208637974516307453405272814533347695613251043982689106477658360270802872474095378562 (-7862750852801539524033/1807325000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0440_12 : ReplayLeaf 112 9 := (decodeReplayLeaf 16 3776915750050293449477717271491705465782260966262827291905096414875396869221511029851929430279080948998802137789003690583022692977418828484976607396616052565678924108929665932662164525703835256872968785035459542319430943973640278579326567369318530 (-19655236352563050184143/4518312500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0440_13 : ReplayLeaf 112 9 := (decodeReplayLeaf 16 3777752247251511765289841772655994029382592406409429804478509991102244174419125388623174446293150781825419395902223124727151651366634061206879939262422733183861930985578120836781180809385539399898627822743809768916164171399153924070216310255390984 (-1258213712404330901247909/289172000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0440_14 : ReplayLeaf 112 9 := (decodeReplayLeaf 16 3777753263081835667963878997904232948576320488597178011745765730709518530605873020280129990425896669190476091115268625326790204211329381260553207729078797428007541226317798195668922170265292253935511472980915545944280128531388142115844449016090888 (-1258214051643215588859909/289172000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0440 : ChartTree 112 9 :=
  .split 2 true
    (.split 1 true
      (.split 0 true
        (.split 0 false
          (.split 2 false
            (.split 1 false
              (.split 2 false
                (.leaf leaf_relativeHlawka330Band1Box0440_0)
                (.split 1 false
                  (.leaf leaf_relativeHlawka330Band1Box0440_1)
                  (.split 0 false
                    (.leaf leaf_relativeHlawka330Band1Box0440_2)
                    (.split 0 true
                      (.leaf leaf_relativeHlawka330Band1Box0440_3)
                      (.leaf leaf_relativeHlawka330Band1Box0440_4)))))
              (.leaf leaf_relativeHlawka330Band1Box0440_5))
            (.split 1 false
              (.leaf leaf_relativeHlawka330Band1Box0440_6)
              (.leaf leaf_relativeHlawka330Band1Box0440_7)))
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band1Box0440_8)
              (.leaf leaf_relativeHlawka330Band1Box0440_9))
            (.leaf leaf_relativeHlawka330Band1Box0440_10)))
        (.split 2 false
          (.leaf leaf_relativeHlawka330Band1Box0440_11)
          (.leaf leaf_relativeHlawka330Band1Box0440_12)))
      (.leaf leaf_relativeHlawka330Band1Box0440_13))
    (.leaf leaf_relativeHlawka330Band1Box0440_14)

private def supportIndex_relativeHlawka330Band1Box0440 {n : ℕ} (start : ℕ) (h : start+n≤112)
    (j : Fin n) : Fin 112 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0440_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0440.support (supportIndex_relativeHlawka330Band1Box0440 0 (by decide) j)).witness).Valid supportGridRelative27d8n128 (27/19:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0440_through112 : ∀ j : Fin 48, ((model_relativeHlawka330Band1Box0440.support (supportIndex_relativeHlawka330Band1Box0440 64 (by decide) j)).witness).Valid supportGridRelative27d8n128 (27/19:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0440 : ∀ j, ((model_relativeHlawka330Band1Box0440.support j).witness).Valid supportGridRelative27d8n128 (27/19:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0440 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0440_through64 a
    rwa [hEq] at hValid
  by_cases ht112 : j.val<112
  · let a : Fin 48 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0440 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0440_through112 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0440_0_valid : leaf_relativeHlawka330Band1Box0440_0.Valid model_relativeHlawka330Band1Box0440 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0440) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band1Box0440_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0440_1_valid : leaf_relativeHlawka330Band1Box0440_1.Valid model_relativeHlawka330Band1Box0440 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0440) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka330Band1Box0440_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0440_2_valid : leaf_relativeHlawka330Band1Box0440_2.Valid model_relativeHlawka330Band1Box0440 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0440) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band1Box0440_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0440_3_valid : leaf_relativeHlawka330Band1Box0440_3.Valid model_relativeHlawka330Band1Box0440 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0440) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false) leaf_relativeHlawka330Band1Box0440_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0440_4_valid : leaf_relativeHlawka330Band1Box0440_4.Valid model_relativeHlawka330Band1Box0440 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0440) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true true) leaf_relativeHlawka330Band1Box0440_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0440_5_valid : leaf_relativeHlawka330Band1Box0440_5.Valid model_relativeHlawka330Band1Box0440 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0440) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band1Box0440_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0440_6_valid : leaf_relativeHlawka330Band1Box0440_6.Valid model_relativeHlawka330Band1Box0440 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0440) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka330Band1Box0440_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0440_7_valid : leaf_relativeHlawka330Band1Box0440_7.Valid model_relativeHlawka330Band1Box0440 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0440) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) leaf_relativeHlawka330Band1Box0440_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0440_8_valid : leaf_relativeHlawka330Band1Box0440_8.Valid model_relativeHlawka330Band1Box0440 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0440) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band1Box0440_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0440_9_valid : leaf_relativeHlawka330Band1Box0440_9.Valid model_relativeHlawka330Band1Box0440 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0440) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0440_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0440_10_valid : leaf_relativeHlawka330Band1Box0440_10.Valid model_relativeHlawka330Band1Box0440 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0440) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) leaf_relativeHlawka330Band1Box0440_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0440_11_valid : leaf_relativeHlawka330Band1Box0440_11.Valid model_relativeHlawka330Band1Box0440 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0440) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false) leaf_relativeHlawka330Band1Box0440_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0440_12_valid : leaf_relativeHlawka330Band1Box0440_12.Valid model_relativeHlawka330Band1Box0440 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0440) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka330Band1Box0440_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0440_13_valid : leaf_relativeHlawka330Band1Box0440_13.Valid model_relativeHlawka330Band1Box0440 (((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0440) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka330Band1Box0440_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0440_14_valid : leaf_relativeHlawka330Band1Box0440_14.Valid model_relativeHlawka330Band1Box0440 ((tailRatioRanges (1/4:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0440) (R:=(tailRatioRanges (1/4:ℚ)).bisect 2 true true) leaf_relativeHlawka330Band1Box0440_14 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0440 : tree_relativeHlawka330Band1Box0440.Valid model_relativeHlawka330Band1Box0440 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0440_0_valid,⟨leaf_relativeHlawka330Band1Box0440_1_valid,⟨leaf_relativeHlawka330Band1Box0440_2_valid,⟨leaf_relativeHlawka330Band1Box0440_3_valid,leaf_relativeHlawka330Band1Box0440_4_valid⟩⟩⟩⟩,leaf_relativeHlawka330Band1Box0440_5_valid⟩,⟨leaf_relativeHlawka330Band1Box0440_6_valid,leaf_relativeHlawka330Band1Box0440_7_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band1Box0440_8_valid,leaf_relativeHlawka330Band1Box0440_9_valid⟩,leaf_relativeHlawka330Band1Box0440_10_valid⟩⟩,⟨leaf_relativeHlawka330Band1Box0440_11_valid,leaf_relativeHlawka330Band1Box0440_12_valid⟩⟩,leaf_relativeHlawka330Band1Box0440_13_valid⟩,leaf_relativeHlawka330Band1Box0440_14_valid⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0440 (p : ℝ) (hpa : (1079/320 : ℝ)≤p) (hpb : p≤(27/8 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (553577437/451831250 : ℝ) (19621849989/9036625000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0440.orders model_relativeHlawka330Band1Box0440.signs := by
    simpa only [model_relativeHlawka330Band1Box0440,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0440.orders model_relativeHlawka330Band1Box0440.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0440.orders model_relativeHlawka330Band1Box0440.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0440.caps j).Valid (1079/320 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0440_0_valid
    · exact cap_relativeHlawka330Band1Box0440_1_valid
    · exact cap_relativeHlawka330Band1Box0440_2_valid
    · exact cap_relativeHlawka330Band1Box0440_3_valid
    · exact cap_relativeHlawka330Band1Box0440_4_valid
    · exact cap_relativeHlawka330Band1Box0440_5_valid
    · exact cap_relativeHlawka330Band1Box0440_6_valid
    · exact cap_relativeHlawka330Band1Box0440_7_valid
    · exact cap_relativeHlawka330Band1Box0440_8_valid
  have hExtra : model_relativeHlawka330Band1Box0440.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0440.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0440,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0440.signs i (model_relativeHlawka330Band1Box0440.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0440 p (1079/320 : ℝ) (27/8:ℚ) (27/19:ℚ) supportGridRelative27d8n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative27d8n128,support_relativeHlawka330Band1Box0440,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0440 valid_relativeHlawka330Band1Box0440
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (1079/320 : ℝ)≤p) (hb : p≤(27/8 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,1,0]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (553577437/451831250 : ℝ) (19621849989/9036625000 : ℝ) (720403/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band1Box0440 p ha hb X h he ht

#print axioms solution
