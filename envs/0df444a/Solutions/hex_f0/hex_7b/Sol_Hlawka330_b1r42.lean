-- Prove2me | solution 1 for Hlawka330.b1r42
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:58:05.537011+00:00
-- url     : https://prove2.me/submissions/e2d06587-d1f3-4fb3-bb98-12ce0d3af9ac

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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (539/160 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2284558518171/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1571239419113/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12284558518171/10000000000000 : ℝ) ^ (539/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12284558518171/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(539/160:ℚ)) ⟨12284558518171, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (3463949484321/2500000000000 : ℝ) ^ (539/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3463949484321/2500000000000:ℚ)) (y:=(3:ℚ)) (p:=(539/160:ℚ)) ⟨3463949484321, 2500000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (539/160 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(276283817/225706250:ℚ),(9811332849/4514125000:ℚ),(720403/1000000:ℚ),(2284558518171/10000000000000:ℚ),(1571239419113/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band1Box0420_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(215377/100000000:ℚ),(215377/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0420_0_valid : cap_relativeHlawka330Band1Box0420_0.Valid (539/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0420_0) (p:=(539/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(907226247/1000000000000:ℚ)⟩,⟨(907226247/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(907226247/1000000000000:ℚ),(907226247/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0420_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2000000001603/2000000000000:ℚ),(215377/100000000:ℚ),(1109113/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0420_1_valid : cap_relativeHlawka330Band1Box0420_1.Valid (539/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0420_1) (p:=(539/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(93715279379/10000000000000:ℚ)⟩,⟨(907226247/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(907226247/1000000000000:ℚ),(93715279379/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0420_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9977656584969/10000000000000:ℚ),(40057/2000000:ℚ),(215239/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0420_2_valid : cap_relativeHlawka330Band1Box0420_2.Valid (539/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0420_2) (p:=(539/160:ℚ)) (caps:=![⟨(907226247/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(907226247/1000000000000:ℚ),(907226247/1000000000000:ℚ)⟩,⟨(93715279379/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(93715279379/10000000000000:ℚ),(907226247/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0420_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2000000001603/2000000000000:ℚ),(1109113/100000000:ℚ),(215377/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0420_3_valid : cap_relativeHlawka330Band1Box0420_3.Valid (539/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0420_3) (p:=(539/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(907226247/1000000000000:ℚ)⟩,⟨(93715279379/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(93715279379/10000000000000:ℚ),(907226247/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0420_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9955343197469/10000000000000:ℚ),(100079/5000000:ℚ),(100079/5000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0420_4_valid : cap_relativeHlawka330Band1Box0420_4.Valid (539/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0420_4) (p:=(539/160:ℚ)) (caps:=![⟨(907226247/1000000000000:ℚ),(907226247/1000000000000:ℚ)⟩,⟨(907226247/1000000000000:ℚ),(93715279379/10000000000000:ℚ)⟩,⟨(93715279379/10000000000000:ℚ),(907226247/1000000000000:ℚ)⟩,⟨(93715279379/10000000000000:ℚ),(93715279379/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0420_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1995531316603/2000000000000:ℚ),(110841/10000000:ℚ),(40057/2000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0420_5_valid : cap_relativeHlawka330Band1Box0420_5.Valid (539/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0420_5) (p:=(539/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(907226247/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(93715279379/10000000000000:ℚ)⟩,⟨(93715279379/10000000000000:ℚ),(907226247/1000000000000:ℚ)⟩,⟨(93715279379/10000000000000:ℚ),(93715279379/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0420_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2000000001603/2000000000000:ℚ),(1109113/100000000:ℚ),(1109113/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0420_6_valid : cap_relativeHlawka330Band1Box0420_6.Valid (539/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0420_6) (p:=(539/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(93715279379/10000000000000:ℚ)⟩,⟨(93715279379/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(93715279379/10000000000000:ℚ),(93715279379/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0420_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1995531316603/2000000000000:ℚ),(40057/2000000:ℚ),(110841/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0420_7_valid : cap_relativeHlawka330Band1Box0420_7.Valid (539/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0420_7) (p:=(539/160:ℚ)) (caps:=![⟨(907226247/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(907226247/1000000000000:ℚ),(93715279379/10000000000000:ℚ)⟩,⟨(93715279379/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(93715279379/10000000000000:ℚ),(93715279379/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0420 : ChartReplay 128 101 8 where
  parameters := θ
  orders := ![![0,2,1],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative27d8n128 (by decide) (27/19:ℚ) 31805108160546296051332293164513009931471162078826096135651945133081104255926553118819662198564468601377098752853541258548917547119931442960723140853641184122166963954427283011646205030439232820913014349523498160738050565620182360342827811520693256185703301413783000610505256346422647705740820781712051845799127796786726298322659820608157562515776574039888606214076134904801906757799635338057446356804005518733066183609922380216461009945876029785114945505842642078394368726287422244903769332090755764023530583487816609895091088802347373893063354186858699632238129702483083298841942324180740915228001283244714851681750316227013459999684573040128290175888120380641564219877592267340899328680048555833792066893880335977701977113440370620547204232254458603213069971767637502041988500383338682959246079389979274654200594575262421717517610239059329608070578585890147393144922000673768641005370238880028235417054134394887049161220684263048248067310703875546888800166303214941034745360795312717534472158437926840733288172141279374127266029978140372433739412950292973921841117798181845102048996555347546637499618392721761146264695974618657429147868938683235222312684504830495720913510829092545932655522980402527474752802402989392577523415877082455067000824854638494529808007725685408006572428973698612492361687366251052131094180724365679091082942281371023045484528712463594786992680229103120568608653145440441341340388920269523569589535184472536143842949991469341185698086569611165679542118651199398239982603372477831810738443057376161888958756061893911757773876587800302042825603573757041878365342923115278734635116006389719809648015480310711639801233014188951248769023772256335520841447073811559952280967456761519570729738599327393514231960845901992910878094412479920736678332825415192408234812247778486552485749187018254822917557118029729054867411178424590864893535665677947377600429985552291130977272197948839524827531325175082782742674529241395440875501279005066081065552012689948476219653555730167020876766957596161476589410669182158810545560425831012548816342184890144166152090271371803320989940010072260105725160201211241924320888437886316006577494114171545091240509341235335118128970513898447703142472363481756599793823395552854580712883089796810866765764316060783768651146651863390353435861744133360823358628659790724098315283284627720628363965065758919221468235381545237842258294647887549452494849894666412711007631255712010359453915056033122626307538729753084777773572181875815706060332763246640573238476738577932051033888298070438500866787057535396043570695604623839193725318052628982408817822772519504933852364 j.val
  caps := ![cap_relativeHlawka330Band1Box0420_0,cap_relativeHlawka330Band1Box0420_1,cap_relativeHlawka330Band1Box0420_2,cap_relativeHlawka330Band1Box0420_3,cap_relativeHlawka330Band1Box0420_4,cap_relativeHlawka330Band1Box0420_5,cap_relativeHlawka330Band1Box0420_6,cap_relativeHlawka330Band1Box0420_7]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0420_0 : ReplayLeaf 101 8 := (decodeReplayLeaf 16 3771444227457214008329115671234160095150521093819768839597222777136020273285821095418341834621423964727259666191450809613940799465302573824971453239203387579429503965614392534100331995699572402245457774217501300694857059320844512692151559142265088 (-4902143101411479574792709/1128531250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0420_1 : ReplayLeaf 101 8 := (decodeReplayLeaf 16 3771242832583795357990105776198412939117329929115440719151703087347059568608816615109154280904207127660487469032356498666883810302140915458488233280146463689914482338365747451052258362271522549619254701762155569907115840906150680706424958897115394 (-78430100696720106957199271/18056500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0420_2 : ReplayLeaf 101 8 := (decodeReplayLeaf 16 3771408334785773822642389753303690436734478780972945790095398502853813080918880405160177498486379817474545902153288594122345326941592948117625055485019901773111828645136381551909616840820485594436850204290497467768305928051546331035187946212315392 (-15686709183190288407086523/3611300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0420_3 : ReplayLeaf 101 8 := (decodeReplayLeaf 16 3771229418414135285098479473755914351481810210494892359982437551835929646154027455624047033671544423074849306331761717872188054001952700750089988025743297109342607090728037970143008792960478295111931773471095191384665317497844192795858640043643008 (-39214910898329264371774271/9028250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0420_4 : ReplayLeaf 101 8 := (decodeReplayLeaf 16 3771251037367179489211616891787953067150340864093217824566191271310320396971444717740136272577880388502438065454234337506167498835546868393526615591736249060856579099632876785427500165527586809808652862738206060388877827241252137598426442239594755 (-7843027054473746032720623/1805650000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0420_5 : ReplayLeaf 101 8 := (decodeReplayLeaf 16 3771226527204752263712003354250212750547198508632145369908109129348448820523219057941787541826068527197683080273841424794845273637018513711849130437969874805382896934876930917547098202594734976291862448185154670611981898018474732948433934867779843 (-78429761614711548221874927/18056500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0420_6 : ReplayLeaf 101 8 := (decodeReplayLeaf 16 3771970349424126771605551289385816806100037581299863163217201220959303850847567039844436410769522212330420782109182693959853721915330086580651714517736486395353736148221838356271957321767646087779311899568315421048052583576755608835782304974000387 (-15689046179501494656664023/3611300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0420_7 : ReplayLeaf 101 8 := (decodeReplayLeaf 16 3770360284407900388316082123111909661023115567563668342871626755357332207293100529342970422455349917859943124732855205235286453030421095104711328336338044420150606253107521166320110942630641169686537597187044198750929562892313260008939720985301248 (-78411745870632699010793001/18056500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0420_8 : ReplayLeaf 101 8 := (decodeReplayLeaf 16 3770376772115462906917396527412118729127308963325322890938037037139911245591475014169559047822827300716560247718029059586955494451573525029101900179924473500788474369161848128128607477590270760306072675166696007539621092503799614715975005899346178 (-78412090099732274088549271/18056500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0420_9 : ReplayLeaf 101 8 := (decodeReplayLeaf 16 3769292542549903535151631078741632861143039730341060023363414578135638682287925250021511937294224320068016096028009986803909360024224766623612941758636273824069389054269256179111308119158040829097734257638130249705838868237350090692616439536705666 (-15677908195474670569500831/3611300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0420_10 : ReplayLeaf 101 8 := (decodeReplayLeaf 16 3771802685326844115375514367333628384918108113780765547429601357029598854045049345111587841484903730062686792698910834715576724990434343017459152363637677589424665386207194327922834023118618640238289868686080529660909802402271718700984342722138374 (-15688348761625156403940831/3611300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0420_11 : ReplayLeaf 101 8 := (decodeReplayLeaf 16 3771802997890020161018023944969700449271174094840079593111532849964757280513060355582652977561824052457830202859193617942875854477668170869010919319751878547826423391502312315588736390578212126682338880487309137649509701426846416525675678493331715 (-7844175151864863678420277/1805650000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0420_12 : ReplayLeaf 101 8 := (decodeReplayLeaf 16 3764197059505133883501043573554591138068674421090039242254301694402941295376806566308891746972953286107077382884321247594655996557615134669075711638447154094090119772448044158360443872227652675201340322476486013796965855994604424420250559421309058 (-7828357063598294049765277/1805650000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0420 : ChartTree 101 8 :=
  .split 1 true
    (.split 0 true
      (.split 2 false
        (.split 1 false
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band1Box0420_0)
            (.leaf leaf_relativeHlawka330Band1Box0420_1))
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band1Box0420_2)
            (.leaf leaf_relativeHlawka330Band1Box0420_3)))
        (.split 2 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band1Box0420_4)
            (.leaf leaf_relativeHlawka330Band1Box0420_5))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band1Box0420_6)
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band1Box0420_7)
              (.leaf leaf_relativeHlawka330Band1Box0420_8)))))
      (.leaf leaf_relativeHlawka330Band1Box0420_9))
    (.split 2 false
      (.leaf leaf_relativeHlawka330Band1Box0420_10)
      (.split 0 true
        (.leaf leaf_relativeHlawka330Band1Box0420_11)
        (.leaf leaf_relativeHlawka330Band1Box0420_12)))

private def supportIndex_relativeHlawka330Band1Box0420 {n : ℕ} (start : ℕ) (h : start+n≤101)
    (j : Fin n) : Fin 101 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0420_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0420.support (supportIndex_relativeHlawka330Band1Box0420 0 (by decide) j)).witness).Valid supportGridRelative27d8n128 (27/19:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0420_through101 : ∀ j : Fin 37, ((model_relativeHlawka330Band1Box0420.support (supportIndex_relativeHlawka330Band1Box0420 64 (by decide) j)).witness).Valid supportGridRelative27d8n128 (27/19:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0420 : ∀ j, ((model_relativeHlawka330Band1Box0420.support j).witness).Valid supportGridRelative27d8n128 (27/19:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0420 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0420_through64 a
    rwa [hEq] at hValid
  by_cases ht101 : j.val<101
  · let a : Fin 37 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0420 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0420_through101 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0420_0_valid : leaf_relativeHlawka330Band1Box0420_0.Valid model_relativeHlawka330Band1Box0420 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0420) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band1Box0420_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0420_1_valid : leaf_relativeHlawka330Band1Box0420_1.Valid model_relativeHlawka330Band1Box0420 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0420) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band1Box0420_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0420_2_valid : leaf_relativeHlawka330Band1Box0420_2.Valid model_relativeHlawka330Band1Box0420 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0420) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band1Box0420_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0420_3_valid : leaf_relativeHlawka330Band1Box0420_3.Valid model_relativeHlawka330Band1Box0420 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0420) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band1Box0420_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0420_4_valid : leaf_relativeHlawka330Band1Box0420_4.Valid model_relativeHlawka330Band1Box0420 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0420) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band1Box0420_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0420_5_valid : leaf_relativeHlawka330Band1Box0420_5.Valid model_relativeHlawka330Band1Box0420 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0420) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band1Box0420_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0420_6_valid : leaf_relativeHlawka330Band1Box0420_6.Valid model_relativeHlawka330Band1Box0420 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0420) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false) leaf_relativeHlawka330Band1Box0420_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0420_7_valid : leaf_relativeHlawka330Band1Box0420_7.Valid model_relativeHlawka330Band1Box0420 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0420) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band1Box0420_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0420_8_valid : leaf_relativeHlawka330Band1Box0420_8.Valid model_relativeHlawka330Band1Box0420 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0420) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band1Box0420_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0420_9_valid : leaf_relativeHlawka330Band1Box0420_9.Valid model_relativeHlawka330Band1Box0420 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0420) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka330Band1Box0420_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0420_10_valid : leaf_relativeHlawka330Band1Box0420_10.Valid model_relativeHlawka330Band1Box0420 (((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0420) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false) leaf_relativeHlawka330Band1Box0420_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0420_11_valid : leaf_relativeHlawka330Band1Box0420_11.Valid model_relativeHlawka330Band1Box0420 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0420) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka330Band1Box0420_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0420_12_valid : leaf_relativeHlawka330Band1Box0420_12.Valid model_relativeHlawka330Band1Box0420 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0420) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka330Band1Box0420_12 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0420 : tree_relativeHlawka330Band1Box0420.Valid model_relativeHlawka330Band1Box0420 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0420_0_valid,leaf_relativeHlawka330Band1Box0420_1_valid⟩,⟨leaf_relativeHlawka330Band1Box0420_2_valid,leaf_relativeHlawka330Band1Box0420_3_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band1Box0420_4_valid,leaf_relativeHlawka330Band1Box0420_5_valid⟩,⟨leaf_relativeHlawka330Band1Box0420_6_valid,⟨leaf_relativeHlawka330Band1Box0420_7_valid,leaf_relativeHlawka330Band1Box0420_8_valid⟩⟩⟩⟩,leaf_relativeHlawka330Band1Box0420_9_valid⟩,⟨leaf_relativeHlawka330Band1Box0420_10_valid,⟨leaf_relativeHlawka330Band1Box0420_11_valid,leaf_relativeHlawka330Band1Box0420_12_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0420 (p : ℝ) (hpa : (539/160 : ℝ)≤p) (hpb : p≤(27/8 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (276283817/225706250 : ℝ) (9811332849/4514125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0420.orders model_relativeHlawka330Band1Box0420.signs := by
    simpa only [model_relativeHlawka330Band1Box0420,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0420.orders model_relativeHlawka330Band1Box0420.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0420.orders model_relativeHlawka330Band1Box0420.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0420.caps j).Valid (539/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0420_0_valid
    · exact cap_relativeHlawka330Band1Box0420_1_valid
    · exact cap_relativeHlawka330Band1Box0420_2_valid
    · exact cap_relativeHlawka330Band1Box0420_3_valid
    · exact cap_relativeHlawka330Band1Box0420_4_valid
    · exact cap_relativeHlawka330Band1Box0420_5_valid
    · exact cap_relativeHlawka330Band1Box0420_6_valid
    · exact cap_relativeHlawka330Band1Box0420_7_valid
  have hExtra : model_relativeHlawka330Band1Box0420.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0420.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0420,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0420.signs i (model_relativeHlawka330Band1Box0420.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0420 p (539/160 : ℝ) (27/8:ℚ) (27/19:ℚ) supportGridRelative27d8n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative27d8n128,support_relativeHlawka330Band1Box0420,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0420 valid_relativeHlawka330Band1Box0420
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (539/160 : ℝ)≤p) (hb : p≤(27/8 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,2,0],![2,0,1]]]
    let E : Fin 1 → Prop := ![((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (276283817/225706250 : ℝ) (9811332849/4514125000 : ℝ) (720403/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band1Box0420 p ha hb X h he ht

#print axioms solution
