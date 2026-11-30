-- Prove2me | solution 1 for Hlawka330.b1r45
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:42:29.287135+00:00
-- url     : https://prove2.me/submissions/ee2ac057-aa5a-44fd-8016-43142cefe524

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

def gridExponentsRelative1081d320n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10222679984285, 10222679984288), (10446805249434, 10446805249437), (10672363063932, 10672363063935),
  (10899340997386, 10899340997389), (11127726909063, 11127726909066), (11357508937031, 11357508937034), (11588675487845, 11588675487848),
  (11821215226771, 11821215226774), (12055117068482, 12055117068485), (12290370168221, 12290370168224), (12526963913391, 12526963913394),
  (12764887915546, 12764887915549), (13004132002758, 13004132002761), (13244686212350, 13244686212353), (13486540783949, 13486540783952),
  (13729686152865, 13729686152868), (13974112943766, 13974112943769), (14219811964630, 14219811964633), (14466774200959, 14466774200962),
  (14714990810255, 14714990810258), (14964453116718, 14964453116721), (15215152606177, 15215152606180), (15467080921230, 15467080921233),
  (15720229856581, 15720229856584), (15974591354576, 15974591354579), (16230157500906, 16230157500909), (16486920520495, 16486920520498),
  (16744872773542, 16744872773545), (17004006751715, 17004006751718), (17264315074504, 17264315074507), (17525790485697, 17525790485700),
  (17788425850001, 17788425850004), (18052214149788, 18052214149791), (18317148481953, 18317148481956), (18583222054899, 18583222054902),
  (18850428185620, 18850428185623), (19118760296897, 19118760296900), (19388211914590, 19388211914593), (19658776665025, 19658776665028),
  (19930448272472, 19930448272475), (20203220556712, 20203220556715), (20477087430686, 20477087430689), (20752042898220, 20752042898223),
  (21028081051835, 21028081051838), (21305196070619, 21305196070622), (21583382218179, 21583382218182), (21862633840650, 21862633840653),
  (22142945364778, 22142945364781), (22424311296057, 22424311296060), (22706726216929, 22706726216932), (22990184785041, 22990184785044),
  (23274681731551, 23274681731554), (23560211859495, 23560211859498), (23846770042195, 23846770042198), (24134351221723, 24134351221726),
  (24422950407406, 24422950407409), (24712562674379, 24712562674382), (25003183162179, 25003183162182), (25294807073381, 25294807073384),
  (25587429672273, 25587429672276), (25881046283571, 25881046283574), (26175652291170, 26175652291173), (26471243136930, 26471243136933),
  (26767814319494, 26767814319497)
]

def supportGridRelative1081d320n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative1081d320n64[i.val]!⟩

theorem supportGridValidRelative1081d320n64 : supportGridRelative1081d320n64.Valid (1081/761:ℚ) (1081/761:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (27/8 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (455975716821/2000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (78377701891/500000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (2455975716821/2000000000000 : ℝ) ^ (27/8 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2455975716821/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(27/8:ℚ)) ⟨2455975716821, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (553897304877/400000000000 : ℝ) ^ (27/8 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(553897304877/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(27/8:ℚ)) ⟨553897304877, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (27/8 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(13864681/11306250:ℚ),(54502873/25125000:ℚ),(720403/1000000:ℚ),(455975716821/2000000000000:ℚ),(78377701891/500000000000:ℚ)⟩
private def cap_relativeHlawka330Band1Box0450_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(212203/100000000:ℚ),(212203/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0450_0_valid : cap_relativeHlawka330Band1Box0450_0.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0450_0) (p:=(27/8:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(895511761/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0450_1 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2000000000361/2000000000000:ℚ),(40919/100000000:ℚ),(212203/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0450_1_valid : cap_relativeHlawka330Band1Box0450_1.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0450_1) (p:=(27/8:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(431583729/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(431583729/5000000000000:ℚ),(895511761/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0450_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1999571791611/2000000000000:ℚ),(191743/50000000:ℚ),(21219/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0450_2_valid : cap_relativeHlawka330Band1Box0450_2.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0450_2) (p:=(27/8:ℚ)) (caps:=![⟨(431583729/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(431583729/5000000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(895511761/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0450_3 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(1999571791611/2000000000000:ℚ),(191743/50000000:ℚ),(40917/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0450_3_valid : cap_relativeHlawka330Band1Box0450_3.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0450_3) (p:=(27/8:ℚ)) (caps:=![⟨(431583729/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(431583729/5000000000000:ℚ),(431583729/5000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(431583729/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0450_4 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(2498929547019/2500000000000:ℚ),(383463/100000000:ℚ),(383463/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0450_4_valid : cap_relativeHlawka330Band1Box0450_4.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0450_4) (p:=(27/8:ℚ)) (caps:=![⟨(431583729/5000000000000:ℚ),(431583729/5000000000000:ℚ)⟩,⟨(431583729/5000000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(431583729/5000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(895511761/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0450_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9977866633087/10000000000000:ℚ),(247859/12500000:ℚ),(212069/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0450_5_valid : cap_relativeHlawka330Band1Box0450_5.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0450_5) (p:=(27/8:ℚ)) (caps:=![⟨(895511761/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(895511761/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0450_6 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9977866633087/10000000000000:ℚ),(212069/100000000:ℚ),(247859/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0450_6_valid : cap_relativeHlawka330Band1Box0450_6.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0450_6) (p:=(27/8:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4645340293/500000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(4645340293/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0450_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000002027/10000000000000:ℚ),(1097537/100000000:ℚ),(212203/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0450_7_valid : cap_relativeHlawka330Band1Box0450_7.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0450_7) (p:=(27/8:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(895511761/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0450_8 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9977866636381/10000000000000:ℚ),(247859/12500000:ℚ),(1096849/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0450_8_valid : cap_relativeHlawka330Band1Box0450_8.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0450_8) (p:=(27/8:ℚ)) (caps:=![⟨(895511761/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(4645340293/500000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(4645340293/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0450_9 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000002027/10000000000000:ℚ),(1097537/100000000:ℚ),(1097537/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0450_9_valid : cap_relativeHlawka330Band1Box0450_9.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0450_9) (p:=(27/8:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4645340293/500000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(4645340293/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0450_10 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9977866636381/10000000000000:ℚ),(1096849/100000000:ℚ),(247859/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0450_10_valid : cap_relativeHlawka330Band1Box0450_10.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0450_10) (p:=(27/8:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4645340293/500000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(4645340293/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0450 : ChartReplay 64 110 11 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative1081d320n64 (by decide) (1081/761:ℚ) 2995499776341799450932544687891670632468958688111789901508721053224051652009850171872849105130680986731710345850719801508833245689542763616394123095069783829466725519811316455388069172181627395833404950302409396690587124105166726973884007116240414108819861351940519695482803942491049679159916631712865054282629661961994482843720317644564200515075031339471728007798530117295590504119039664391225865130776059567765166562055896404680197667000550099843445758934790416708638365535777294171763692031527147071747929028153705518459656689843016565319749528667455092428179496625825275349444493548015014856170322564010566160923981947228642210853872822722758189237935383738234239145063481238685691472126997475656847967489896480990378430799704977236180111945662110000738769237227829175524460874410205167483497718615916830450834808904124106206302667241824639789765978555853398673149211536097960481363896887695750409244995742891224075981163321621192418475801231154699628475667489400953038568343737858439282200003697749643193223846210467061252070639638088336890663440412395022048111753437658455891908780260318193303943523782351930915304603728774829122914454533593674828406401067670640038485567804886115913232795598471996315006783838451678564193663834455468657035536326281581758733815221265423867160894157241512864391203566835410630266070155703156505688333011909966394947866992679476988409068803665758998153844509348921887752017791630700433891988106375536354662330807828370209597793870005567549078352017673568918952994609341193604026489046585258036336143381371519259954438114192967541770868425246767641571467025809712742054955457845102071766712244702443410761946694347005245703528019333075212557586454093938066609326098301473892276600075990441332183783650634790393997573330624722373803824611085750709198658993033548709147371571943988556849506060711453174284052521570230509324547728108285657056758299438365360892765399029874609673084753709391582145489750502577202474462327047379779588677108637469450744327982271069870225549008548854953484123202228996716212145815503304363371763108200078607815585269198799495305569368074912077442053114879256835042261392836348316171403518623583778670397131482654069415946884543052773388365907024856307634690030896807272959261360660158027766456713742230484081053552601174055229325917990258416191172438226008832872465798335482407478348766835897193349026156082078258567748850734772816572572868916030638134552085869264016518397346803063464452273706565587827688278330380050224995290120748895915569568717253658826669967201448201220841817373816094955261352347764967973466187739016571507475893147681333493645474805107422669736247762618755781309333691021028762027735819563478348489166166875699754042931164336529831291254376295405408000033792709771039402813008531355253448805752516363974704240040286585666435006937876336021996387218721611201621 j.val
  caps := ![cap_relativeHlawka330Band1Box0450_0,cap_relativeHlawka330Band1Box0450_1,cap_relativeHlawka330Band1Box0450_2,cap_relativeHlawka330Band1Box0450_3,cap_relativeHlawka330Band1Box0450_4,cap_relativeHlawka330Band1Box0450_5,cap_relativeHlawka330Band1Box0450_6,cap_relativeHlawka330Band1Box0450_7,cap_relativeHlawka330Band1Box0450_8,cap_relativeHlawka330Band1Box0450_9,cap_relativeHlawka330Band1Box0450_10]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0450_0 : ReplayLeaf 110 11 := (decodeReplayLeaf 16 3782590230332674333994181869016510105655417175275055049494100879433019986031422529204787142133477745736128584077459951188147331570342833734404181497224457570321996155611269009147041148615457251276404707078101844741253726996864229969002884385681664 (-437844673060347959841007/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0450_1 : ReplayLeaf 110 11 := (decodeReplayLeaf 16 3782691422661079566767404911068211353597946110924139894700422330530439436734627901394147897444939893286509570061140934997351813972429022758806370984886549882216516520320914037108185945249275203254750433402380085014918307413453041308737675642482944 (-21892819192443604498793/5025000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0450_2 : ReplayLeaf 110 11 := (decodeReplayLeaf 16 3782985752985655887856337147154783977696473395575213152594555519771616554843347377359561511084122099869071463836749072401399761011960241635237556669025174431505655283663729313040665014742177988414422292283697557944411580653972398158212047340716161 (-87578090674644680358383/20100000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0450_3 : ReplayLeaf 110 11 := (decodeReplayLeaf 16 3783087075548718211365403082128654038367136509928649992892363894887576625699669793422108053405536399848316488170999709062065773922733910511546719004338402281772216317253359805167932411652736154137703640469886842792802099405356666105836295610232963 (-87580436038911079919633/20100000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0450_4 : ReplayLeaf 110 11 := (decodeReplayLeaf 16 3783439724952650971896584314738824537153482985910334311020687372657437335858608961492236017843388749749654136893914100843313043742099226783425331705307475291402987111530579731863039308772480074681579150704010312518925150185081004228298730454331652 (-218971499593759679577893/50250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0450_5 : ReplayLeaf 110 11 := (decodeReplayLeaf 16 3783363329302918087918780709997299844986717623075496462614192987394211832291124482699721293311349129802114349449464457823595633564521441110188254080829670371160785612676543551423809928253609131241707788316904497403924501184675914519325749668163840 (-6682344884412363733/1533508300781250000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0450_6 : ReplayLeaf 110 11 := (decodeReplayLeaf 16 3783284172678458297658886430066570550992091481049993173861440138892144892378132827757202126234925172681680101265163486297396816341678526158487842894008803098908509664254899018402384499440955613585517191584237379973783803718001484393255544651460864 (-437924992406130579571489/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0450_7 : ReplayLeaf 110 11 := (decodeReplayLeaf 16 3783136590765268135770309790282455308866826889751807045246795485004271332477042859229838031736505499284224120780342578481234358518867226415669067058804737017853736080898280978942232806557592714134377183493819176355315439519401191412245028553568512 (-17516316575556956415847/4020000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0450_8 : ReplayLeaf 110 11 := (decodeReplayLeaf 16 3783303629736198170102004810449195423193789591699795860289359765851618770305137118942457309286769593211394610041262627260337366088973932140883182589505717586676751475029347810196310536354649933052422239083847923080054482835912732269662864305143938 (-437927239428594527086741/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0450_9 : ReplayLeaf 110 11 := (decodeReplayLeaf 16 3783317773219936962331870292396857326710098388142283324593334244726172473163311748752977329028536764854073402738666000344258315028457224573514212610481096749486592700658089486154651324393273252419420502041183371850809729912540039913847120611197056 (-21896444131055779156781/5025000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0450_10 : ReplayLeaf 110 11 := (decodeReplayLeaf 16 3782918760278150884041191572534979883900839622195734416044629946981986989837112537599633609433270326591325763505936676450773304411083424345991607493437025440078568313797534942448511806512304285516261723357654354118541497966828879433155330743734400 (-437882691089081600735869/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0450_11 : ReplayLeaf 110 11 := (decodeReplayLeaf 16 3782660765422847108731947417251294456261568546649458397681059741304012700357032537462272246493608300082604408505056056381093745651889164251534766853365933723613833891580952829779419484574824149319823703654177130054947530441349656791418768412573824 (-437852828628757793435869/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0450_12 : ReplayLeaf 110 11 := (decodeReplayLeaf 16 3782603566361540023375170998801410033215107198240237480090566596729309130666942962045652498398477484569929477614987685184414034473573713072671877766549128505039407953066917039838043256500312923144149000053415680232165543177833794009125317722247296 (-87569242502856062732111/20100000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0450_13 : ReplayLeaf 110 11 := (decodeReplayLeaf 16 3783430426198148523417169498696895830373961482909553612210940539686035359432667835690634140442561918501467384713537131518399975852391344942131199464761392575310860371351629118784586907076909896322035446150124855113191060684471487539854525368578313 (-87588386001470057115287/20100000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0450_14 : ReplayLeaf 110 11 := (decodeReplayLeaf 16 3782165483022685953504176589348276176727552941985595663837759630686157352646618744132655959755692963827803584513150909003518466944639802348395213181294425744037923693246925711842946379778969124811740352371452063614246624864111810651923256438108425 (-87559099344745612005287/20100000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0450 : ChartTree 110 11 :=
  .split 2 true
    (.split 1 true
      (.split 0 false
        (.split 0 true
          (.split 2 false
            (.split 1 false
              (.split 2 false
                (.leaf leaf_relativeHlawka330Band1Box0450_0)
                (.split 1 false
                  (.leaf leaf_relativeHlawka330Band1Box0450_1)
                  (.split 0 false
                    (.leaf leaf_relativeHlawka330Band1Box0450_2)
                    (.split 0 true
                      (.leaf leaf_relativeHlawka330Band1Box0450_3)
                      (.leaf leaf_relativeHlawka330Band1Box0450_4)))))
              (.leaf leaf_relativeHlawka330Band1Box0450_5))
            (.split 1 false
              (.leaf leaf_relativeHlawka330Band1Box0450_6)
              (.leaf leaf_relativeHlawka330Band1Box0450_7)))
          (.leaf leaf_relativeHlawka330Band1Box0450_8))
        (.split 1 false
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band1Box0450_9)
            (.leaf leaf_relativeHlawka330Band1Box0450_10))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band1Box0450_11)
            (.leaf leaf_relativeHlawka330Band1Box0450_12))))
      (.leaf leaf_relativeHlawka330Band1Box0450_13))
    (.leaf leaf_relativeHlawka330Band1Box0450_14)

private def supportIndex_relativeHlawka330Band1Box0450 {n : ℕ} (start : ℕ) (h : start+n≤110)
    (j : Fin n) : Fin 110 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0450_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0450.support (supportIndex_relativeHlawka330Band1Box0450 0 (by decide) j)).witness).Valid supportGridRelative1081d320n64 (1081/761:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0450_through110 : ∀ j : Fin 46, ((model_relativeHlawka330Band1Box0450.support (supportIndex_relativeHlawka330Band1Box0450 64 (by decide) j)).witness).Valid supportGridRelative1081d320n64 (1081/761:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0450 : ∀ j, ((model_relativeHlawka330Band1Box0450.support j).witness).Valid supportGridRelative1081d320n64 (1081/761:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0450 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0450_through64 a
    rwa [hEq] at hValid
  by_cases ht110 : j.val<110
  · let a : Fin 46 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0450 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0450_through110 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0450_0_valid : leaf_relativeHlawka330Band1Box0450_0.Valid model_relativeHlawka330Band1Box0450 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0450) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band1Box0450_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0450_1_valid : leaf_relativeHlawka330Band1Box0450_1.Valid model_relativeHlawka330Band1Box0450 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0450) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka330Band1Box0450_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0450_2_valid : leaf_relativeHlawka330Band1Box0450_2.Valid model_relativeHlawka330Band1Box0450 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0450) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band1Box0450_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0450_3_valid : leaf_relativeHlawka330Band1Box0450_3.Valid model_relativeHlawka330Band1Box0450 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0450) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false) leaf_relativeHlawka330Band1Box0450_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0450_4_valid : leaf_relativeHlawka330Band1Box0450_4.Valid model_relativeHlawka330Band1Box0450 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0450) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true true) leaf_relativeHlawka330Band1Box0450_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0450_5_valid : leaf_relativeHlawka330Band1Box0450_5.Valid model_relativeHlawka330Band1Box0450 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0450) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band1Box0450_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0450_6_valid : leaf_relativeHlawka330Band1Box0450_6.Valid model_relativeHlawka330Band1Box0450 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0450) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka330Band1Box0450_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0450_7_valid : leaf_relativeHlawka330Band1Box0450_7.Valid model_relativeHlawka330Band1Box0450 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0450) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false true).bisect 1 false true) leaf_relativeHlawka330Band1Box0450_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0450_8_valid : leaf_relativeHlawka330Band1Box0450_8.Valid model_relativeHlawka330Band1Box0450 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0450) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true true) leaf_relativeHlawka330Band1Box0450_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0450_9_valid : leaf_relativeHlawka330Band1Box0450_9.Valid model_relativeHlawka330Band1Box0450 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0450) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band1Box0450_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0450_10_valid : leaf_relativeHlawka330Band1Box0450_10.Valid model_relativeHlawka330Band1Box0450 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0450) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0450_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0450_11_valid : leaf_relativeHlawka330Band1Box0450_11.Valid model_relativeHlawka330Band1Box0450 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0450) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band1Box0450_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0450_12_valid : leaf_relativeHlawka330Band1Box0450_12.Valid model_relativeHlawka330Band1Box0450 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0450) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band1Box0450_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0450_13_valid : leaf_relativeHlawka330Band1Box0450_13.Valid model_relativeHlawka330Band1Box0450 (((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0450) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka330Band1Box0450_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0450_14_valid : leaf_relativeHlawka330Band1Box0450_14.Valid model_relativeHlawka330Band1Box0450 ((tailRatioRanges (1/4:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0450) (R:=(tailRatioRanges (1/4:ℚ)).bisect 2 true true) leaf_relativeHlawka330Band1Box0450_14 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0450 : tree_relativeHlawka330Band1Box0450.Valid model_relativeHlawka330Band1Box0450 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0450_0_valid,⟨leaf_relativeHlawka330Band1Box0450_1_valid,⟨leaf_relativeHlawka330Band1Box0450_2_valid,⟨leaf_relativeHlawka330Band1Box0450_3_valid,leaf_relativeHlawka330Band1Box0450_4_valid⟩⟩⟩⟩,leaf_relativeHlawka330Band1Box0450_5_valid⟩,⟨leaf_relativeHlawka330Band1Box0450_6_valid,leaf_relativeHlawka330Band1Box0450_7_valid⟩⟩,leaf_relativeHlawka330Band1Box0450_8_valid⟩,⟨⟨leaf_relativeHlawka330Band1Box0450_9_valid,leaf_relativeHlawka330Band1Box0450_10_valid⟩,⟨leaf_relativeHlawka330Band1Box0450_11_valid,leaf_relativeHlawka330Band1Box0450_12_valid⟩⟩⟩,leaf_relativeHlawka330Band1Box0450_13_valid⟩,leaf_relativeHlawka330Band1Box0450_14_valid⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0450 (p : ℝ) (hpa : (27/8 : ℝ)≤p) (hpb : p≤(1081/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (13864681/11306250 : ℝ) (54502873/25125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0450.orders model_relativeHlawka330Band1Box0450.signs := by
    simpa only [model_relativeHlawka330Band1Box0450,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0450.orders model_relativeHlawka330Band1Box0450.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0450.orders model_relativeHlawka330Band1Box0450.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0450.caps j).Valid (27/8 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0450_0_valid
    · exact cap_relativeHlawka330Band1Box0450_1_valid
    · exact cap_relativeHlawka330Band1Box0450_2_valid
    · exact cap_relativeHlawka330Band1Box0450_3_valid
    · exact cap_relativeHlawka330Band1Box0450_4_valid
    · exact cap_relativeHlawka330Band1Box0450_5_valid
    · exact cap_relativeHlawka330Band1Box0450_6_valid
    · exact cap_relativeHlawka330Band1Box0450_7_valid
    · exact cap_relativeHlawka330Band1Box0450_8_valid
    · exact cap_relativeHlawka330Band1Box0450_9_valid
    · exact cap_relativeHlawka330Band1Box0450_10_valid
  have hExtra : model_relativeHlawka330Band1Box0450.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0450.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0450,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0450.signs i (model_relativeHlawka330Band1Box0450.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0450 p (27/8 : ℝ) (1081/320:ℚ) (1081/761:ℚ) supportGridRelative1081d320n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative1081d320n64,support_relativeHlawka330Band1Box0450,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0450 valid_relativeHlawka330Band1Box0450
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (27/8 : ℝ)≤p) (hb : p≤(1081/320 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,1,0]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (13864681/11306250 : ℝ) (54502873/25125000 : ℝ) (720403/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band1Box0450 p ha hb X h he ht

#print axioms solution
