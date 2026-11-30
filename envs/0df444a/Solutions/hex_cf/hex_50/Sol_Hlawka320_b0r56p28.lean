-- Prove2me | solution 1 for Hlawka320.b0r56p28
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T11:39:05.757136+00:00
-- url     : https://prove2.me/submissions/c2bfcc7a-ef0e-409f-a814-b8364e5a55b0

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

def gridExponentsRelative257d80n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10113635724457, 10113635724460), (10227670295896, 10227670295899), (10342102029993, 10342102029996),
  (10456929262366, 10456929262369), (10572150348183, 10572150348186), (10687763661790, 10687763661793), (10803767596348, 10803767596351),
  (10920160563473, 10920160563476), (11036940992892, 11036940992895), (11154107332103, 11154107332106), (11271658046052, 11271658046055),
  (11389591616807, 11389591616810), (11507906543246, 11507906543249), (11626601340758, 11626601340761), (11745674540941, 11745674540944),
  (11865124691313, 11865124691316), (11984950355036, 11984950355039), (12105150110631, 12105150110634), (12225722551717, 12225722551720),
  (12346666286746, 12346666286749), (12467979938748, 12467979938751), (12589662145081, 12589662145084), (12711711557186, 12711711557189),
  (12834126840351, 12834126840354), (12956906673479, 12956906673482), (13080049748858, 13080049748861), (13203554771941, 13203554771944),
  (13327420461130, 13327420461133), (13451645547562, 13451645547565), (13576228774905, 13576228774908), (13701168899153, 13701168899156),
  (13826464688428, 13826464688431), (13952114922790, 13952114922793), (14078118394044, 14078118394047), (14204473905556, 14204473905559),
  (14331180272075, 14331180272078), (14458236319551, 14458236319554), (14585640884965, 14585640884968), (14713392816159, 14713392816162),
  (14841490971669, 14841490971672), (14969934220563, 14969934220566), (15098721442285, 15098721442288), (15227851526492, 15227851526495),
  (15357323372911, 15357323372914), (15487135891181, 15487135891184), (15617288000712, 15617288000715), (15747778630541, 15747778630544),
  (15878606719191, 15878606719194), (16009771214532, 16009771214535), (16141271073649, 16141271073652), (16273105262707, 16273105262710),
  (16405272756826, 16405272756829), (16537772539950, 16537772539953), (16670603604723, 16670603604726), (16803764952368, 16803764952371),
  (16937255592570, 16937255592573), (17071074543352, 17071074543355), (17205220830968, 17205220830971), (17339693489784, 17339693489787),
  (17474491562169, 17474491562172), (17609614098388, 17609614098391), (17745060156495, 17745060156498), (17880828802226, 17880828802229),
  (18016919108899, 18016919108902), (18153330157313, 18153330157316), (18290061035648, 18290061035651), (18427110839367, 18427110839370),
  (18564478671125, 18564478671128), (18702163640670, 18702163640673), (18840164864756, 18840164864759), (18978481467048, 18978481467051),
  (19117112578037, 19117112578040), (19256057334953, 19256057334956), (19395314881677, 19395314881680), (19534884368658, 19534884368661),
  (19674764952832, 19674764952835), (19814955797537, 19814955797540), (19955456072440, 19955456072443), (20096264953452, 20096264953455),
  (20237381622652, 20237381622655), (20378805268218, 20378805268221), (20520535084343, 20520535084346), (20662570271169, 20662570271172),
  (20804910034711, 20804910034714), (20947553586788, 20947553586791), (21090500144957, 21090500144960), (21233748932435, 21233748932438),
  (21377299178043, 21377299178046), (21521150116132, 21521150116135), (21665300986521, 21665300986524), (21809751034435, 21809751034438),
  (21954499510436, 21954499510439), (22099545670368, 22099545670371), (22244888775291, 22244888775294), (22390528091424, 22390528091427),
  (22536462890085, 22536462890088), (22682692447632, 22682692447635), (22829216045408, 22829216045411), (22976032969683, 22976032969686),
  (23123142511599, 23123142511602), (23270543967116, 23270543967119), (23418236636958, 23418236636961), (23566219826559, 23566219826562),
  (23714492846013, 23714492846016), (23863055010024, 23863055010027), (24011905637850, 24011905637853), (24161044053259, 24161044053262),
  (24310469584477, 24310469584480), (24460181564141, 24460181564144), (24610179329252, 24610179329255), (24760462221125, 24760462221128),
  (24911029585349, 24911029585352), (25061880771736, 25061880771739), (25213015134277, 25213015134280), (25364432031103, 25364432031106),
  (25516130824434, 25516130824437), (25668110880542, 25668110880545), (25820371569707, 25820371569710), (25972912266175, 25972912266178),
  (26125732348118, 26125732348121), (26278831197591, 26278831197594), (26432208200497, 26432208200500), (26585862746543, 26585862746546),
  (26739794229205, 26739794229208), (26894002045687, 26894002045690), (27048485596884, 27048485596887), (27203244287348, 27203244287351),
  (27358277525247, 27358277525250)
]

def supportGridRelative257d80n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative257d80n128[i.val]!⟩

theorem supportGridValidRelative257d80n128 : supportGridRelative257d80n128.Valid (257/177:ℚ) (257/177:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (513/160 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2413335622337/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (66935200979/400000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12413335622337/10000000000000 : ℝ) ^ (513/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12413335622337/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(513/160:ℚ)) ⟨12413335622337, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (3521678911703/2500000000000 : ℝ) ^ (513/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3521678911703/2500000000000:ℚ)) (y:=(3:ℚ)) (p:=(513/160:ℚ)) ⟨3521678911703, 2500000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (513/160 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(3320857/2850000:ℚ),(24633869/10687500:ℚ),(709413/1000000:ℚ),(2413335622337/10000000000000:ℚ),(66935200979/400000000000:ℚ)⟩
private def cap_relativeHlawka320Band0BoxCap560280_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2500000000523/2500000000000:ℚ),(317227/100000000:ℚ),(317227/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560280_0_valid : cap_relativeHlawka320Band0BoxCap560280_0.Valid (513/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560280_0) (p:=(513/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(12719432333/10000000000000:ℚ)⟩,⟨(12719432333/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12719432333/10000000000000:ℚ),(12719432333/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560280_1 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1246432942449/1250000000000:ℚ),(162509/6250000:ℚ),(6339/2000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560280_1_valid : cap_relativeHlawka320Band0BoxCap560280_1.Valid (513/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560280_1) (p:=(513/160:ℚ)) (caps:=![⟨(12719432333/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12719432333/10000000000000:ℚ),(12719432333/10000000000000:ℚ)⟩,⟨(117393797833/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(117393797833/10000000000000:ℚ),(12719432333/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560280_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1250000001321/1250000000000:ℚ),(291737/20000000:ℚ),(317227/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560280_2_valid : cap_relativeHlawka320Band0BoxCap560280_2.Valid (513/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560280_2) (p:=(513/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(12719432333/10000000000000:ℚ)⟩,⟨(117393797833/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(117393797833/10000000000000:ℚ),(12719432333/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560280_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1246432942449/1250000000000:ℚ),(6339/2000000:ℚ),(162509/6250000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560280_3_valid : cap_relativeHlawka320Band0BoxCap560280_3.Valid (513/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560280_3) (p:=(513/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(12719432333/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(117393797833/10000000000000:ℚ)⟩,⟨(12719432333/10000000000000:ℚ),(12719432333/10000000000000:ℚ)⟩,⟨(12719432333/10000000000000:ℚ),(117393797833/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560280_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1246432942449/1250000000000:ℚ),(728709/50000000:ℚ),(162509/6250000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560280_4_valid : cap_relativeHlawka320Band0BoxCap560280_4.Valid (513/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560280_4) (p:=(513/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(12719432333/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(117393797833/10000000000000:ℚ)⟩,⟨(117393797833/10000000000000:ℚ),(12719432333/10000000000000:ℚ)⟩,⟨(117393797833/10000000000000:ℚ),(117393797833/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560280_5 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1250000001321/1250000000000:ℚ),(317227/100000000:ℚ),(291737/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560280_5_valid : cap_relativeHlawka320Band0BoxCap560280_5.Valid (513/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560280_5) (p:=(513/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(117393797833/10000000000000:ℚ)⟩,⟨(12719432333/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12719432333/10000000000000:ℚ),(117393797833/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560280_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1246432942449/1250000000000:ℚ),(162509/6250000:ℚ),(728709/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560280_6_valid : cap_relativeHlawka320Band0BoxCap560280_6.Valid (513/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560280_6) (p:=(513/160:ℚ)) (caps:=![⟨(12719432333/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12719432333/10000000000000:ℚ),(117393797833/10000000000000:ℚ)⟩,⟨(117393797833/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(117393797833/10000000000000:ℚ),(117393797833/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560280_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9942980089791/10000000000000:ℚ),(519577/20000000:ℚ),(519577/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560280_7_valid : cap_relativeHlawka320Band0BoxCap560280_7.Valid (513/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560280_7) (p:=(513/160:ℚ)) (caps:=![⟨(12719432333/10000000000000:ℚ),(12719432333/10000000000000:ℚ)⟩,⟨(12719432333/10000000000000:ℚ),(117393797833/10000000000000:ℚ)⟩,⟨(117393797833/10000000000000:ℚ),(12719432333/10000000000000:ℚ)⟩,⟨(117393797833/10000000000000:ℚ),(117393797833/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560280_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1250000001321/1250000000000:ℚ),(291737/20000000:ℚ),(291737/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560280_8_valid : cap_relativeHlawka320Band0BoxCap560280_8.Valid (513/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560280_8) (p:=(513/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(117393797833/10000000000000:ℚ)⟩,⟨(117393797833/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(117393797833/10000000000000:ℚ),(117393797833/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band0BoxCap560280 : ChartReplay 128 94 9 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative257d80n128 (by decide) (257/177:ℚ) 1846476404333958511817062233303347873612578392606770762076483626701169868427355176263148174205525141077013064285375672259644649144751789284735311342095616256412480899441807057052773901212690761461233870617727226395723009503424276294366532635598235859509664897589667189102198219403143219527701024826657033773901908897593135550136633579441512300777366689173612961264390638648664607975825114505381020285161482833877938130488660186193233983641752280749252752836277028060089951440699092108202683015885801554300737926982782065248674729103166086021173280910885563811900506380088127982380131853977091625503303848385102482779273223523636869058592089640028570889905519716730230482196572744247596743581155402881900834414182491254010342901655103909656644609710973654566705581451328517267512956754420530585050732981249991967132377605545079155868185071632535188516243688793360844762201476094045370248738345607233136147944513487760139847376613132548958782111544130679000603647859223170330134380876609957970002094513767854658677201545878815783617850041159719894998256200015196351415228896425155877886961006568523115083964834172646745146409505935620656614582619043817181213037576763760391856835110921209237528276100711100634310340637188885143961142192424213304047621819018023657053489665981184811863876544377735440147293945938892142367674329996689667622596186508272365957573312030677964016694757822892341311338245185700681790561821481104195091140406761616830119632212513269836128181414450963800617776393362826712580902753247720207992979509623826340242695489006591600492943428161635106838890741355477606439390542911064189221339834193849700329943872247256973130677573563588592082013157337822904871680668064290090659700388280477059558497890214625045116173220303146740668456225970247236737697551011639440801060588543218713197134006068882738562075555652121581682902495262658653029807952052249724552827227730191519634445077543127175872856560412786866713510265057491564621899315101697336694517211555746918862314316282653666307183540806884193075687583819754905286662401590231813436247184252608288178647125734143829760126452802249517953241475964302176016653035895557813855457561277458972261536137607549336826571795480370133815865488929811430403158557303140116303648474368415724349875524123939639604796988822408022701883210378261488679036139848888720547227930534579507918906186641729240210571624054385433761297082169278400072110496336969631880105258685578343864 j.val
  caps := ![cap_relativeHlawka320Band0BoxCap560280_0,cap_relativeHlawka320Band0BoxCap560280_1,cap_relativeHlawka320Band0BoxCap560280_2,cap_relativeHlawka320Band0BoxCap560280_3,cap_relativeHlawka320Band0BoxCap560280_4,cap_relativeHlawka320Band0BoxCap560280_5,cap_relativeHlawka320Band0BoxCap560280_6,cap_relativeHlawka320Band0BoxCap560280_7,cap_relativeHlawka320Band0BoxCap560280_8]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0BoxCap560280_0 : ReplayLeaf 94 9 := (decodeReplayLeaf 16 3464018261144808382123248232343393539258191989859452674076530546830118881151458173884090967683158523576371374300870111137286106626881749511184054287091829386320644188758489514925801724436155650580739060834138662430978592004891822125743732990222592 (-4737819325647810557339/1187500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560280_1 : ReplayLeaf 94 9 := (decodeReplayLeaf 16 3462449350280159035425396158982191960098775416465083089715291395497825002343836925620788531668238393083760240530274375223504737427565861901545947301161476363547375165720897276209553551294872964054220749826166808210511338065331361582044941168177280 (-2367836706363846406179/593750000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560280_2 : ReplayLeaf 94 9 := (decodeReplayLeaf 16 3461819170822389256679720650337508565402049772855542101990812590790858527073866958673820097111684266241493619786117853344966720596777077617371333131573142227742830370047496079963364526453231245372776413664782149446086491956109145426843375339118850 (-4734811538332652507197/1187500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560280_3 : ReplayLeaf 94 9 := (decodeReplayLeaf 16 3464759114014004797258964358411822079583364478351893470800031789895862695421917481822452925992889300797427217917593307319188699772687047275508768944104006718309077117835166099168508790140005954807664427386036629508193308030363233777249678196547840 (-592354068367387919259/148437500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560280_4 : ReplayLeaf 94 9 := (decodeReplayLeaf 16 3462845550153356476302292136735197735857020750836503008868053037536546304569794258286305320685771625373853765907250558046148716592601047670785820017518728776242089760722783381946572100523045992391998666075717322536761341840340730295477436137672832 (-1184053829614178056759/296875000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560280_5 : ReplayLeaf 94 9 := (decodeReplayLeaf 16 3463941761307350054201247909589989279976236332908268153821331789849138960836374491980660731795544956036158310535414313391607334285141015449194289511693983545099184062711578367559972232997694620207916212644786349708961388303874791635828227332972802 (-2368857398060118491643/593750000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560280_6 : ReplayLeaf 94 9 := (decodeReplayLeaf 16 3463193250640327284203658065212968844997192042038318127432395542488725452784477872701275247378629167011040416421103573639958186189120720404471840595517268676790063202637618873966297573674010553981648905838297620640932845340007251451866047448690818 (-592086369665541335683/148437500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560280_7 : ReplayLeaf 94 9 := (decodeReplayLeaf 16 3464074782985899062033922786518546139262348416191111454289262271888665241388439769892720626100936500843464315534599584659723137375510405767849456412399679123890421747406497921324492797608798338248390535582901185476220586550393744625886703023104258 (-947579327712377809681/237500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560280_8 : ReplayLeaf 94 9 := (decodeReplayLeaf 16 3464917687732236854459512673338656872807189699899380053262003261571826728871850179335880484329311894461960752619875072513069323504306197777713436917088342793529186348921959509085004733911315875554177275805410919255826628377104994937574356996661504 (-1184762366963223013009/296875000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560280_9 : ReplayLeaf 94 9 := (decodeReplayLeaf 16 3462917309449304069551259629490907546233629825603075523964870870945949787323202292530320851750686660404547319649331612991226001884147253189310434006879964361963128348835575429490383716491324126546492218325365077898002460503672412741306028242616448 (-1184078392214192682777/296875000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560280_10 : ReplayLeaf 94 9 := (decodeReplayLeaf 16 3462847295297759445746093271288716056890672311914818249399735360012594502091212804256838947038518001175201598039140092414532020810172362320714818836226530514701738020486642124066065102071551338556771118129297160098557639496210369982643800232648834 (-2368108895620697262247/593750000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560280_11 : ReplayLeaf 94 9 := (decodeReplayLeaf 16 3465021120096740991044381389498204201866730606137825248408848568697865568221566626519346094949802805500440087595895525830275126321401207923110251864365843924060263423140729073877081350017644359330501163650205928542338025963160739046460258883281152 (-1516541125376893407/380000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560280_12 : ReplayLeaf 94 9 := (decodeReplayLeaf 16 3464259221306990148681143483997179344351102541836442831289402611272309203856774513425262983859206578740527843534451917342328697170337695739387076436632361385253210302074614637885146662303934681316392702968721540023892602134812141095188536229945472 (-4738148873423512009233/1187500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560280_13 : ReplayLeaf 94 9 := (decodeReplayLeaf 16 3464330876415211976048447341227068803853848761526104114915082845268839280627992688800547163779129350533533506232396227754050615940882680126788422104022552189538238119052319083566554420384271637787629084563848513218432386775437909195534573107486978 (-1184561723240513469259/296875000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560280_14 : ReplayLeaf 94 9 := (decodeReplayLeaf 16 3462838647716541543834677708779262752077155313950059993724771615552174899981616007472620060044039539673861485322716037087517768588037257334709992508084734868414753033857697186612175914337357651440315235796995723969445842872469859384599962742759682 (-2368102945754811647893/593750000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560280_15 : ReplayLeaf 94 9 := (decodeReplayLeaf 16 3464939072262899029495417426529224210247346852492270546685013959325476419529443006565669030004305932521197199821912843421840997457298500744489147838687532882100277427803998371007741302336148181594462980846674963844892895129817177690266462166786306 (-18956315046511406266537/4750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560280_16 : ReplayLeaf 94 9 := (decodeReplayLeaf 16 3464872105602324999334720903538368894158353344288684373581010065629806398787412272053558925881278999995919218434586834172324930447136569760113738267667124615273718509463823397512734811058270911955949969918539828110910428176440367608402630647025794 (-1184746789576142200509/296875000000000000000:ℚ) true)

private def tree_relativeHlawka320Band0BoxCap560280 : ChartTree 94 9 :=
  .split 2 true
    (.split 1 false
      (.split 0 true
        (.split 2 false
          (.split 1 true
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band0BoxCap560280_0)
              (.leaf leaf_relativeHlawka320Band0BoxCap560280_1))
            (.leaf leaf_relativeHlawka320Band0BoxCap560280_2))
          (.split 1 true
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band0BoxCap560280_3)
              (.leaf leaf_relativeHlawka320Band0BoxCap560280_4))
            (.leaf leaf_relativeHlawka320Band0BoxCap560280_5)))
        (.leaf leaf_relativeHlawka320Band0BoxCap560280_6))
      (.split 0 true
        (.split 2 false
          (.leaf leaf_relativeHlawka320Band0BoxCap560280_7)
          (.split 0 false
            (.leaf leaf_relativeHlawka320Band0BoxCap560280_8)
            (.leaf leaf_relativeHlawka320Band0BoxCap560280_9)))
        (.leaf leaf_relativeHlawka320Band0BoxCap560280_10)))
    (.split 0 true
      (.split 1 true
        (.split 1 false
          (.split 0 false
            (.leaf leaf_relativeHlawka320Band0BoxCap560280_11)
            (.leaf leaf_relativeHlawka320Band0BoxCap560280_12))
          (.leaf leaf_relativeHlawka320Band0BoxCap560280_13))
        (.split 2 false
          (.leaf leaf_relativeHlawka320Band0BoxCap560280_14)
          (.leaf leaf_relativeHlawka320Band0BoxCap560280_15)))
      (.leaf leaf_relativeHlawka320Band0BoxCap560280_16))

private def supportIndex_relativeHlawka320Band0BoxCap560280 {n : ℕ} (start : ℕ) (h : start+n≤94)
    (j : Fin n) : Fin 94 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band0BoxCap560280_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560280.support (supportIndex_relativeHlawka320Band0BoxCap560280 0 (by decide) j)).witness).Valid supportGridRelative257d80n128 (257/177:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560280_through94 : ∀ j : Fin 30, ((model_relativeHlawka320Band0BoxCap560280.support (supportIndex_relativeHlawka320Band0BoxCap560280 64 (by decide) j)).witness).Valid supportGridRelative257d80n128 (257/177:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560280 : ∀ j, ((model_relativeHlawka320Band0BoxCap560280.support j).witness).Valid supportGridRelative257d80n128 (257/177:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560280 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560280_through64 a
    rwa [hEq] at hValid
  by_cases ht94 : j.val<94
  · let a : Fin 30 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560280 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560280_through94 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band0BoxCap560280_0_valid : leaf_relativeHlawka320Band0BoxCap560280_0.Valid model_relativeHlawka320Band0BoxCap560280 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560280) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560280_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560280_1_valid : leaf_relativeHlawka320Band0BoxCap560280_1.Valid model_relativeHlawka320Band0BoxCap560280 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560280) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560280_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560280_2_valid : leaf_relativeHlawka320Band0BoxCap560280_2.Valid model_relativeHlawka320Band0BoxCap560280 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560280) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560280_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560280_3_valid : leaf_relativeHlawka320Band0BoxCap560280_3.Valid model_relativeHlawka320Band0BoxCap560280 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560280) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560280_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560280_4_valid : leaf_relativeHlawka320Band0BoxCap560280_4.Valid model_relativeHlawka320Band0BoxCap560280 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560280) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560280_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560280_5_valid : leaf_relativeHlawka320Band0BoxCap560280_5.Valid model_relativeHlawka320Band0BoxCap560280 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560280) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560280_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560280_6_valid : leaf_relativeHlawka320Band0BoxCap560280_6.Valid model_relativeHlawka320Band0BoxCap560280 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560280) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560280_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560280_7_valid : leaf_relativeHlawka320Band0BoxCap560280_7.Valid model_relativeHlawka320Band0BoxCap560280 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560280) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560280_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560280_8_valid : leaf_relativeHlawka320Band0BoxCap560280_8.Valid model_relativeHlawka320Band0BoxCap560280 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560280) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false true).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560280_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560280_9_valid : leaf_relativeHlawka320Band0BoxCap560280_9.Valid model_relativeHlawka320Band0BoxCap560280 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560280) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false true).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560280_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560280_10_valid : leaf_relativeHlawka320Band0BoxCap560280_10.Valid model_relativeHlawka320Band0BoxCap560280 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560280) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560280_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560280_11_valid : leaf_relativeHlawka320Band0BoxCap560280_11.Valid model_relativeHlawka320Band0BoxCap560280 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560280) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560280_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560280_12_valid : leaf_relativeHlawka320Band0BoxCap560280_12.Valid model_relativeHlawka320Band0BoxCap560280 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560280) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560280_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560280_13_valid : leaf_relativeHlawka320Band0BoxCap560280_13.Valid model_relativeHlawka320Band0BoxCap560280 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560280) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 true false).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560280_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560280_14_valid : leaf_relativeHlawka320Band0BoxCap560280_14.Valid model_relativeHlawka320Band0BoxCap560280 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560280) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 true true).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560280_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560280_15_valid : leaf_relativeHlawka320Band0BoxCap560280_15.Valid model_relativeHlawka320Band0BoxCap560280 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560280) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 true true).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560280_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560280_16_valid : leaf_relativeHlawka320Band0BoxCap560280_16.Valid model_relativeHlawka320Band0BoxCap560280 (((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560280) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560280_16 (by decide +kernel)

private theorem valid_relativeHlawka320Band0BoxCap560280 : tree_relativeHlawka320Band0BoxCap560280.Valid model_relativeHlawka320Band0BoxCap560280 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560280_0_valid,leaf_relativeHlawka320Band0BoxCap560280_1_valid⟩,leaf_relativeHlawka320Band0BoxCap560280_2_valid⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560280_3_valid,leaf_relativeHlawka320Band0BoxCap560280_4_valid⟩,leaf_relativeHlawka320Band0BoxCap560280_5_valid⟩⟩,leaf_relativeHlawka320Band0BoxCap560280_6_valid⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560280_7_valid,⟨leaf_relativeHlawka320Band0BoxCap560280_8_valid,leaf_relativeHlawka320Band0BoxCap560280_9_valid⟩⟩,leaf_relativeHlawka320Band0BoxCap560280_10_valid⟩⟩,⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560280_11_valid,leaf_relativeHlawka320Band0BoxCap560280_12_valid⟩,leaf_relativeHlawka320Band0BoxCap560280_13_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560280_14_valid,leaf_relativeHlawka320Band0BoxCap560280_15_valid⟩⟩,leaf_relativeHlawka320Band0BoxCap560280_16_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band0BoxCap560280 (p : ℝ) (hpa : (513/160 : ℝ)≤p) (hpb : p≤(257/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (3320857/2850000 : ℝ) (24633869/10687500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0BoxCap560280.orders model_relativeHlawka320Band0BoxCap560280.signs := by
    simpa only [model_relativeHlawka320Band0BoxCap560280,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0BoxCap560280.orders model_relativeHlawka320Band0BoxCap560280.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0BoxCap560280.orders model_relativeHlawka320Band0BoxCap560280.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0BoxCap560280.caps j).Valid (513/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0BoxCap560280_0_valid
    · exact cap_relativeHlawka320Band0BoxCap560280_1_valid
    · exact cap_relativeHlawka320Band0BoxCap560280_2_valid
    · exact cap_relativeHlawka320Band0BoxCap560280_3_valid
    · exact cap_relativeHlawka320Band0BoxCap560280_4_valid
    · exact cap_relativeHlawka320Band0BoxCap560280_5_valid
    · exact cap_relativeHlawka320Band0BoxCap560280_6_valid
    · exact cap_relativeHlawka320Band0BoxCap560280_7_valid
    · exact cap_relativeHlawka320Band0BoxCap560280_8_valid
  have hExtra : model_relativeHlawka320Band0BoxCap560280.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0BoxCap560280.extra.bound := by
    simp only [model_relativeHlawka320Band0BoxCap560280,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0BoxCap560280.signs i (model_relativeHlawka320Band0BoxCap560280.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0BoxCap560280 p (513/160 : ℝ) (257/80:ℚ) (257/177:ℚ) supportGridRelative257d80n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative257d80n128,support_relativeHlawka320Band0BoxCap560280,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0BoxCap560280 valid_relativeHlawka320Band0BoxCap560280
private def model_relativeHlawka320Band0BoxCap560281 : ChartReplay 128 150 9 where
  parameters := θ
  orders := ![![0,2,1],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative257d80n128 (by decide) (257/177:ℚ) 10551111944284244824262444860676646471213815548135452738162716252429111824106447674196637557462237845707842424800934092156088950321281687461146723207443768132377015043937094526837279533756618101459434896799458064386849096926517424143454821409181816654127619530810955575114137230478847437783974554391767337219365605633016299113358386890100454584675502005475167891302481297206342332220897090950114864459195617071206986155513364209619741753440759806332225068706977506537935308637666532897063507905237262706789690382687667715027617070607197420834659505937981220632911434817812947909192126805606595901306297193383113860178669237795698506832947642197771776216207054372995095686915631358290760671355062527500119227143965318279335875192779825368953257262509500718735530054367843387009607221707872788257619691118543365544225422564553968140550742535752571679559321060433571443935376821545820273959136805991889358102241682117213854601618317328097208287740869475981089957690973828148824431546381122585797862927543252008276372933960855488335668285222704522521958207991228737187539546364177719281439996554538464414467909549792149986504320485756232502015680894462218492342955011497881822375995045997844142559521616053749868996125375597498554157286241187976078492885606376177090634338335368393284603137311650118913391190346395928218444476215313219177016755665685693555477445517919591829165756773651166399482358004460838566213719241174076304568545771757140756007860058823291446788911796635067239133829233191541134518126136503232369526718111372337098176561312340917221632227309923668548742675209657085058100481665050070195524966505075589948077890391253878520093144855699144625715841565367204390795653109694721760810274745582086624964664890627593715943611233308312143239356229732087456806014276894040956555064552225927784243598175601236428493594736127333461875207285894316347525557791742644993159103232733997905951455350803087539679060038309075059378666005390644696200043465580977533339996465289030559932984797684145242011049380614921731882412764700041720799827382617634757390397635535552900203793382898210670996970535149797755378283033597810889639098328613551633351903209651889056387418434847043465951890778759781679711667449697900852940099911064380791088951725435441740593136165499301947812782977760436563288859200813951388757930670887758665263726678971668488825402220594584564347768120466273807466174452840379754459407597812055465094102997547937749673448124586846085003655551824018063355864767013739417920057744703902399212797453164901124009261537024938873896571145089858930230499273737348047594145430682503271873375873534051522581475275836114010452099747309444117909124516246403497423267002503640880718393956354587163083798222653056347213782939871419493815722111751249009958889778567083395679316850502045578846942877134321040412048419415650946389342516927218555116129103818439586730498450781898420115614531557901915566412845024184336712172020244896751291544074261711721031054907287672608108131426382358094111937336873521839824217642283620588816797314820539676954087860319209244061324026805109699534946942082208582504116836958561020129543457717275186250217212909803650207434342512344147748555854649640256567313185126897391915726056731733406138200595908039660285366139567276003891861201553409157218109950796958744423869885956199391781207841728886588452585625915990399800973323350163774160368340822686833518897255728606775390951310595927857583455985056579286110094110185909974949498645105447885005814720640328352905259622455876400290777221894585887043998032965021395354768361772211960094259430289568653463252613893660247052245266979773123585835968064819186280265952427319492125363340608005155911420056487171242228887820999260602773790822970012093937440556450117344684877931552406617893735705039063321270974769557634929039340897865531019437823420172294139112634523013961029351969712025390399162507024248 j.val
  caps := ![cap_relativeHlawka320Band0BoxCap560280_0,cap_relativeHlawka320Band0BoxCap560280_3,cap_relativeHlawka320Band0BoxCap560280_1,cap_relativeHlawka320Band0BoxCap560280_7,cap_relativeHlawka320Band0BoxCap560280_4,cap_relativeHlawka320Band0BoxCap560280_2,cap_relativeHlawka320Band0BoxCap560280_8,cap_relativeHlawka320Band0BoxCap560280_5,cap_relativeHlawka320Band0BoxCap560280_6]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0BoxCap560281_0 : ReplayLeaf 150 9 := (decodeReplayLeaf 16 3464297145639076831369790996114843121955238915612273182826461861702378578501985363358617937197709880235249944970438082485481938505868367758015957627712456850210555132135482823541704738334767348098039429490304429252986350107341035618627932533367040 (-4738200785462388078267/1187500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560281_1 : ReplayLeaf 150 9 := (decodeReplayLeaf 16 3464015161559973922439068179726489758539091294213963031487887880600626778845880919486737595212083800982131444066254271170314737804587672370530848650776845548412544559039471806830031908316146050429132601366278618394651202986561919806482855927030016 (-2368907513892821468679/593750000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560281_2 : ReplayLeaf 150 9 := (decodeReplayLeaf 16 3463642091361840921017748070457533698900683819462139754395804984597594304923426144990880290320118251322869714741372446361758699985219549333274384746755294365650036995587770680745248758644638093357607019399277896218369662202615271273539582773715072 (-4737304905070409150947/1187500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560281_3 : ReplayLeaf 150 9 := (decodeReplayLeaf 16 3463552229448585579263151429036793921231263415471582682865906235240923366377359210025425137270710486005722337152038536302168148383819987397543157925346797456384380849818884597603576089564846591644303156120333630346792541941181827020328267078963328 (-4737181901131781040483/1187500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560281_4 : ReplayLeaf 150 9 := (decodeReplayLeaf 16 3463996277534724728507256888572607491228752357174830043160421221202849036895406699203954764389658579255209414739592196615487225300415170416985170290824653816853176597949471407518239366931086559140642315992458308960360524647257096610563849977970818 (-1184447320039585968241/296875000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560281_5 : ReplayLeaf 150 9 := (decodeReplayLeaf 16 3463723357787741262049313460819784762406324225691973431449804953321562199734931941233675396293265422115071124506192385045704744738335268179079512283866606215038285852823058328497352062724524241366019612836514292671778839168973403708281909876695296 (-4737415948764486582197/1187500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560281_6 : ReplayLeaf 150 9 := (decodeReplayLeaf 16 3463350756434373019806311615816335571055643022445415497843243637214361052428619733270034362544894794776852363436343690453613987275239607846663409538046790772492285045984155713108994197730935095545244151437185482525488110420578742400817981874512000 (-4736906344228443184233/1187500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560281_7 : ReplayLeaf 150 9 := (decodeReplayLeaf 16 3463335492932585507840142044785520963920335546976838163551196541791402908607130172144852802869828079683608391546632803594182203499953001595444071233052641175692144950458253762897680901327598514939799064903022898390528770298987332143776344311476352 (-2368442710595772167661/593750000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560281_8 : ReplayLeaf 150 9 := (decodeReplayLeaf 16 3464015812733258313408813765952476090032607646704759361027722731841850614225241097357326462074357342094253355140258093793784708028165155263623308191393441573517051308066222422629080507210344898634580249055519400230784230031767295734897303927202048 (-2368907973021778043679/593750000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560281_9 : ReplayLeaf 150 9 := (decodeReplayLeaf 16 3464094266090570349255453340349488018736026940261156018146377427548396629321620512908166692614392198573421876128808468762564200112407985172212671359257028624232914539766923821850387272683962839115940969756811651449975171539518954638427768063598848 (-18951692861561644812181/4750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560281_10 : ReplayLeaf 150 9 := (decodeReplayLeaf 16 3463555276939556416671604626457576940002068106652670259208771585495877197951770761369759441883674252805522340438984367730291586317664595913005617591527343297859158255459521997519366127534984811303538646862500578579543211046574350338042886854267008 (-2368593093491153923911/593750000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560281_11 : ReplayLeaf 150 9 := (decodeReplayLeaf 16 3463812620621575087357466322143483178976744226610023971360591140086609045186395274705546513995314076428783459158535652143659071043399058825438041411758582224105514029653672551565538417705544848814098927357199821248996127955610981798882001034748162 (-758006113322530146813/190000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560281_12 : ReplayLeaf 150 9 := (decodeReplayLeaf 16 3463730156036830922315832924484888199173531935172618788363418784565525812498941300843504755168624124075824814421375242075567992793434816821676218793849341189995836234563955934646499125295943910758058233110216945393179273156200779791169210704797952 (-4737425247014933509233/1187500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560281_13 : ReplayLeaf 150 9 := (decodeReplayLeaf 16 3463344974015606603326993202666163783785613694052204948973820019917726110568544557282647288767138220129846127850984018341891953252203965742760203340928910414982963215309919327272231676146842094997935839642707761621150528778509329884192433869029504 (-296056154154588633067/74218750000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560281_14 : ReplayLeaf 150 9 := (decodeReplayLeaf 16 3463931550910249287625260726295980587186460049173794437772544328821129050511607086147887604364029127065322042769459950536217658936655430434926505270658576667169905316154246417748356719961546069843340404646305617276547838789750907209824319860711680 (-18950802810448974512181/4750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560281_15 : ReplayLeaf 150 9 := (decodeReplayLeaf 16 3463710464556708991488153014378554996966860765378353157344390043050715898941782160317558044143245558450945874728863860992833905293282505386317471033379010594798871886715634582548619449119757506918288194678801196234189694022147811973841086456340738 (-757983729179304164313/190000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560281_16 : ReplayLeaf 150 9 := (decodeReplayLeaf 16 3458947574778711180146617336120990323184190739666406721075323151098897206593109648331752218607748243799282119924157983197025177684759399185746096530225937992586005899832509582955635271996574115234313015417896962214446602973211403182360809657172098 (-591360503222470239317/148437500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560281_17 : ReplayLeaf 150 9 := (decodeReplayLeaf 16 3465350639825609757546673584076650028989587886951608850152361876337729753629383342112832560871200341166207510674396589310043541736471622353246472622264811443771507758202505454823551339293103695966371248113221989013682299060852561048194339883524358 (-296227597159676531609/74218750000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560281_18 : ReplayLeaf 150 9 := (decodeReplayLeaf 16 3462917387590098258227578107461876287104871226775461506119229322496008238465392143429656665856021500788838334191943963201751998784001917600766361103279820701928689148616927446304443756774420197044908353664484663690962225884436216026355406975869189 (-592039199142478201227/148437500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560281_19 : ReplayLeaf 150 9 := (decodeReplayLeaf 16 3463651572444862634103257596035318360233580794362791857241851118185656680998070808577059230012302060202724900342879649766172349272249868185067496993002098147281489995703997906050490057221551004904302197227178825844276905786453038478270669660692741 (-18949271211842849397657/4750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560281_20 : ReplayLeaf 150 9 := (decodeReplayLeaf 16 3460474758459291447372693157333420263308287438442947165537567342829879374763821581963017676442533835016221089904968048616330620402122672753615289440380482644388392673423094211731877787124931649260032639833375157956718556558773764561279255064158338 (-18488174837155667887/4638671875000000000:ℚ) true)

private def tree_relativeHlawka320Band0BoxCap560281 : ChartTree 150 9 :=
  .split 1 true
    (.split 0 true
      (.split 2 false
        (.split 1 false
          (.split 0 false
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band0BoxCap560281_0)
              (.leaf leaf_relativeHlawka320Band0BoxCap560281_1))
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band0BoxCap560281_2)
              (.leaf leaf_relativeHlawka320Band0BoxCap560281_3)))
          (.split 0 false
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band0BoxCap560281_4)
              (.leaf leaf_relativeHlawka320Band0BoxCap560281_5))
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band0BoxCap560281_6)
              (.leaf leaf_relativeHlawka320Band0BoxCap560281_7))))
        (.split 1 false
          (.split 0 false
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band0BoxCap560281_8)
              (.leaf leaf_relativeHlawka320Band0BoxCap560281_9))
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band0BoxCap560281_10)
              (.leaf leaf_relativeHlawka320Band0BoxCap560281_11)))
          (.split 2 true
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band0BoxCap560281_12)
              (.leaf leaf_relativeHlawka320Band0BoxCap560281_13))
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band0BoxCap560281_14)
              (.leaf leaf_relativeHlawka320Band0BoxCap560281_15)))))
      (.leaf leaf_relativeHlawka320Band0BoxCap560281_16))
    (.split 2 false
      (.leaf leaf_relativeHlawka320Band0BoxCap560281_17)
      (.split 0 true
        (.split 2 true
          (.leaf leaf_relativeHlawka320Band0BoxCap560281_18)
          (.leaf leaf_relativeHlawka320Band0BoxCap560281_19))
        (.leaf leaf_relativeHlawka320Band0BoxCap560281_20)))

private def supportIndex_relativeHlawka320Band0BoxCap560281 {n : ℕ} (start : ℕ) (h : start+n≤150)
    (j : Fin n) : Fin 150 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band0BoxCap560281_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560281.support (supportIndex_relativeHlawka320Band0BoxCap560281 0 (by decide) j)).witness).Valid supportGridRelative257d80n128 (257/177:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560281_through128 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560281.support (supportIndex_relativeHlawka320Band0BoxCap560281 64 (by decide) j)).witness).Valid supportGridRelative257d80n128 (257/177:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560281_through150 : ∀ j : Fin 22, ((model_relativeHlawka320Band0BoxCap560281.support (supportIndex_relativeHlawka320Band0BoxCap560281 128 (by decide) j)).witness).Valid supportGridRelative257d80n128 (257/177:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560281 : ∀ j, ((model_relativeHlawka320Band0BoxCap560281.support j).witness).Valid supportGridRelative257d80n128 (257/177:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560281 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560281_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560281 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560281_through128 a
    rwa [hEq] at hValid
  by_cases ht150 : j.val<150
  · let a : Fin 22 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560281 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560281_through150 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band0BoxCap560281_0_valid : leaf_relativeHlawka320Band0BoxCap560281_0.Valid model_relativeHlawka320Band0BoxCap560281 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560281) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560281_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560281_1_valid : leaf_relativeHlawka320Band0BoxCap560281_1.Valid model_relativeHlawka320Band0BoxCap560281 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560281) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560281_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560281_2_valid : leaf_relativeHlawka320Band0BoxCap560281_2.Valid model_relativeHlawka320Band0BoxCap560281 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560281) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560281_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560281_3_valid : leaf_relativeHlawka320Band0BoxCap560281_3.Valid model_relativeHlawka320Band0BoxCap560281 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560281) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560281_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560281_4_valid : leaf_relativeHlawka320Band0BoxCap560281_4.Valid model_relativeHlawka320Band0BoxCap560281 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560281) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560281_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560281_5_valid : leaf_relativeHlawka320Band0BoxCap560281_5.Valid model_relativeHlawka320Band0BoxCap560281 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560281) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560281_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560281_6_valid : leaf_relativeHlawka320Band0BoxCap560281_6.Valid model_relativeHlawka320Band0BoxCap560281 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560281) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560281_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560281_7_valid : leaf_relativeHlawka320Band0BoxCap560281_7.Valid model_relativeHlawka320Band0BoxCap560281 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560281) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560281_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560281_8_valid : leaf_relativeHlawka320Band0BoxCap560281_8.Valid model_relativeHlawka320Band0BoxCap560281 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560281) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560281_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560281_9_valid : leaf_relativeHlawka320Band0BoxCap560281_9.Valid model_relativeHlawka320Band0BoxCap560281 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560281) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560281_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560281_10_valid : leaf_relativeHlawka320Band0BoxCap560281_10.Valid model_relativeHlawka320Band0BoxCap560281 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560281) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false true).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560281_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560281_11_valid : leaf_relativeHlawka320Band0BoxCap560281_11.Valid model_relativeHlawka320Band0BoxCap560281 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560281) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560281_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560281_12_valid : leaf_relativeHlawka320Band0BoxCap560281_12.Valid model_relativeHlawka320Band0BoxCap560281 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560281) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560281_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560281_13_valid : leaf_relativeHlawka320Band0BoxCap560281_13.Valid model_relativeHlawka320Band0BoxCap560281 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560281) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560281_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560281_14_valid : leaf_relativeHlawka320Band0BoxCap560281_14.Valid model_relativeHlawka320Band0BoxCap560281 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560281) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560281_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560281_15_valid : leaf_relativeHlawka320Band0BoxCap560281_15.Valid model_relativeHlawka320Band0BoxCap560281 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560281) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560281_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560281_16_valid : leaf_relativeHlawka320Band0BoxCap560281_16.Valid model_relativeHlawka320Band0BoxCap560281 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560281) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560281_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560281_17_valid : leaf_relativeHlawka320Band0BoxCap560281_17.Valid model_relativeHlawka320Band0BoxCap560281 (((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560281) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560281_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560281_18_valid : leaf_relativeHlawka320Band0BoxCap560281_18.Valid model_relativeHlawka320Band0BoxCap560281 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560281) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560281_18 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560281_19_valid : leaf_relativeHlawka320Band0BoxCap560281_19.Valid model_relativeHlawka320Band0BoxCap560281 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560281) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560281_19 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560281_20_valid : leaf_relativeHlawka320Band0BoxCap560281_20.Valid model_relativeHlawka320Band0BoxCap560281 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560281) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560281_20 (by decide +kernel)

private theorem valid_relativeHlawka320Band0BoxCap560281 : tree_relativeHlawka320Band0BoxCap560281.Valid model_relativeHlawka320Band0BoxCap560281 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560281_0_valid,leaf_relativeHlawka320Band0BoxCap560281_1_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560281_2_valid,leaf_relativeHlawka320Band0BoxCap560281_3_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560281_4_valid,leaf_relativeHlawka320Band0BoxCap560281_5_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560281_6_valid,leaf_relativeHlawka320Band0BoxCap560281_7_valid⟩⟩⟩,⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560281_8_valid,leaf_relativeHlawka320Band0BoxCap560281_9_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560281_10_valid,leaf_relativeHlawka320Band0BoxCap560281_11_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560281_12_valid,leaf_relativeHlawka320Band0BoxCap560281_13_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560281_14_valid,leaf_relativeHlawka320Band0BoxCap560281_15_valid⟩⟩⟩⟩,leaf_relativeHlawka320Band0BoxCap560281_16_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560281_17_valid,⟨⟨leaf_relativeHlawka320Band0BoxCap560281_18_valid,leaf_relativeHlawka320Band0BoxCap560281_19_valid⟩,leaf_relativeHlawka320Band0BoxCap560281_20_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band0BoxCap560281 (p : ℝ) (hpa : (513/160 : ℝ)≤p) (hpb : p≤(257/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (3320857/2850000 : ℝ) (24633869/10687500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0BoxCap560281.orders model_relativeHlawka320Band0BoxCap560281.signs := by
    simpa only [model_relativeHlawka320Band0BoxCap560281,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0BoxCap560281.orders model_relativeHlawka320Band0BoxCap560281.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0BoxCap560281.orders model_relativeHlawka320Band0BoxCap560281.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0BoxCap560281.caps j).Valid (513/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0BoxCap560280_0_valid
    · exact cap_relativeHlawka320Band0BoxCap560280_3_valid
    · exact cap_relativeHlawka320Band0BoxCap560280_1_valid
    · exact cap_relativeHlawka320Band0BoxCap560280_7_valid
    · exact cap_relativeHlawka320Band0BoxCap560280_4_valid
    · exact cap_relativeHlawka320Band0BoxCap560280_2_valid
    · exact cap_relativeHlawka320Band0BoxCap560280_8_valid
    · exact cap_relativeHlawka320Band0BoxCap560280_5_valid
    · exact cap_relativeHlawka320Band0BoxCap560280_6_valid
  have hExtra : model_relativeHlawka320Band0BoxCap560281.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0BoxCap560281.extra.bound := by
    simp only [model_relativeHlawka320Band0BoxCap560281,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0BoxCap560281.signs i (model_relativeHlawka320Band0BoxCap560281.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0BoxCap560281 p (513/160 : ℝ) (257/80:ℚ) (257/177:ℚ) supportGridRelative257d80n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative257d80n128,support_relativeHlawka320Band0BoxCap560281,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0BoxCap560281 valid_relativeHlawka320Band0BoxCap560281
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (513/160 : ℝ)≤p) (hb : p≤(257/80 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,0,2],![2,1,0]],![![0,2,1],![1,2,0],![2,0,1]]]
    let E : Fin 2 → Prop := ![((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (3320857/2850000 : ℝ) (24633869/10687500 : ℝ) (709413/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320Band0BoxCap560280 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band0BoxCap560281 p ha hb X h he ht

#print axioms solution
