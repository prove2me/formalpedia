-- Prove2me | solution 1 for Hlawka320.b0r56p96
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T13:49:34.466335+00:00
-- url     : https://prove2.me/submissions/4829aa8d-4ceb-47b7-ae50-1070ae9b99a2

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

def gridExponentsRelative517d160n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10113336794312, 10113336794315), (10227068037759, 10227068037762), (10341192053067, 10341192053070),
  (10455707182872, 10455707182875), (10570611789322, 10570611789325), (10685904253713, 10685904253716), (10801582976117, 10801582976120),
  (10917646375027, 10917646375030), (11034092887013, 11034092887016), (11150920966385, 11150920966388), (11268129084861, 11268129084864),
  (11385715731251, 11385715731254), (11503679411140, 11503679411143), (11622018646591, 11622018646594), (11740731975841, 11740731975844),
  (11859817953016, 11859817953019), (11979275147850, 11979275147853), (12099102145405, 12099102145408), (12219297545809, 12219297545812),
  (12339859963988, 12339859963991), (12460788029415, 12460788029418), (12582080385857, 12582080385860), (12703735691137, 12703735691140),
  (12825752616887, 12825752616890), (12948129848325, 12948129848328), (13070866084023, 13070866084026), (13193960035686, 13193960035689),
  (13317410427937, 13317410427940), (13441215998104, 13441215998107), (13565375496014, 13565375496017), (13689887683790, 13689887683793),
  (13814751335654, 13814751335657), (13939965237733, 13939965237736), (14065528187871, 14065528187874), (14191438995445, 14191438995448),
  (14317696481181, 14317696481184), (14444299476980, 14444299476983), (14571246825745, 14571246825748), (14698537381210, 14698537381213),
  (14826170007775, 14826170007778), (14954143580342, 14954143580345), (15082456984162, 15082456984165), (15211109114672, 15211109114675),
  (15340098877348, 15340098877351), (15469425187552, 15469425187555), (15599086970391, 15599086970394), (15729083160569, 15729083160572),
  (15859412702250, 15859412702253), (15990074548917, 15990074548920), (16121067663244, 16121067663247), (16252391016956, 16252391016959),
  (16384043590707, 16384043590710), (16516024373948, 16516024373951), (16648332364806, 16648332364809), (16780966569960, 16780966569963),
  (16913926004525, 16913926004528), (17047209691931, 17047209691934), (17180816663809, 17180816663812), (17314745959880, 17314745959883),
  (17448996627844, 17448996627847), (17583567723270, 17583567723273), (17718458309493, 17718458309496), (17853667457504, 17853667457507),
  (17989194245853, 17989194245856), (18125037760547, 18125037760550), (18261197094948, 18261197094951), (18397671349682, 18397671349685),
  (18534459632538, 18534459632541), (18671561058379, 18671561058382), (18808974749046, 18808974749049), (18946699833274, 18946699833277),
  (19084735446598, 19084735446601), (19223080731266, 19223080731269), (19361734836161, 19361734836164), (19500696916706, 19500696916709),
  (19639966134792, 19639966134795), (19779541658690, 19779541658693), (19919422662976, 19919422662979), (20059608328449, 20059608328452),
  (20200097842056, 20200097842059), (20340890396819, 20340890396822), (20481985191756, 20481985191759), (20623381431811, 20623381431814),
  (20765078327781, 20765078327784), (20907075096248, 20907075096251), (21049370959505, 21049370959508), (21191965145493, 21191965145496),
  (21334856887730, 21334856887733), (21478045425246, 21478045425249), (21621530002520, 21621530002523), (21765309869414, 21765309869417),
  (21909384281112, 21909384281115), (22053752498055, 22053752498058), (22198413785883, 22198413785886), (22343367415377, 22343367415380),
  (22488612662394, 22488612662397), (22634148807816, 22634148807819), (22779975137487, 22779975137490), (22926090942161, 22926090942164),
  (23072495517446, 23072495517449), (23219188163749, 23219188163752), (23366168186220, 23366168186223), (23513434894704, 23513434894707),
  (23660987603688, 23660987603691), (23808825632247, 23808825632250), (23956948303994, 23956948303997), (24105354947036, 24105354947039),
  (24254044893917, 24254044893920), (24403017481577, 24403017481580), (24552272051301, 24552272051304), (24701807948672, 24701807948675),
  (24851624523527, 24851624523530), (25001721129911, 25001721129914), (25152097126031, 25152097126034), (25302751874216, 25302751874219),
  (25453684740869, 25453684740872), (25604895096426, 25604895096429), (25756382315316, 25756382315319), (25908145775916, 25908145775919),
  (26060184860513, 26060184860516), (26212498955263, 26212498955266), (26365087450152, 26365087450155), (26517949738953, 26517949738956),
  (26671085219193, 26671085219196), (26824493292112, 26824493292115), (26978173362624, 26978173362627), (27132124839285, 27132124839288),
  (27286347134251, 27286347134254)
]

def supportGridRelative517d160n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative517d160n128[i.val]!⟩

theorem supportGridValidRelative517d160n128 : supportGridRelative517d160n128.Valid (517/357:ℚ) (517/357:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (2067/640 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2393876343833/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1657855439931/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12393876343833/10000000000000 : ℝ) ^ (2067/640 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12393876343833/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(2067/640:ℚ)) ⟨12393876343833, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (3512932945941/2500000000000 : ℝ) ^ (2067/640 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3512932945941/2500000000000:ℚ)) (y:=(3:ℚ)) (p:=(2067/640:ℚ)) ⟨3512932945941, 2500000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (2067/640 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(40422289/34450000:ℚ),(98451671/43062500:ℚ),(709413/1000000:ℚ),(2393876343833/10000000000000:ℚ),(1657855439931/10000000000000:ℚ)⟩
private def cap_relativeHlawka320Band0BoxCap560960_0 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000005629/10000000000000:ℚ),(2559/4000000:ℚ),(5999/2000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560960_0_valid : cap_relativeHlawka320Band0BoxCap560960_0.Valid (2067/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560960_0) (p:=(2067/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1211439019/1000000000000:ℚ)⟩,⟨(51656947/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(51656947/400000000000:ℚ),(1211439019/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560960_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000005629/10000000000000:ℚ),(5999/2000000:ℚ),(2559/4000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560960_1_valid : cap_relativeHlawka320Band0BoxCap560960_1.Valid (2067/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560960_1) (p:=(2067/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(51656947/400000000000:ℚ)⟩,⟨(1211439019/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1211439019/1000000000000:ℚ),(51656947/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560960_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000005629/10000000000000:ℚ),(5999/2000000:ℚ),(5999/2000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560960_2_valid : cap_relativeHlawka320Band0BoxCap560960_2.Valid (2067/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560960_2) (p:=(2067/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1211439019/1000000000000:ℚ)⟩,⟨(1211439019/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1211439019/1000000000000:ℚ),(1211439019/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560960_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9997050305629/10000000000000:ℚ),(74981/25000000:ℚ),(267963/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560960_3_valid : cap_relativeHlawka320Band0BoxCap560960_3.Valid (2067/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560960_3) (p:=(2067/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(51656947/400000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1211439019/1000000000000:ℚ)⟩,⟨(1211439019/1000000000000:ℚ),(51656947/400000000000:ℚ)⟩,⟨(1211439019/1000000000000:ℚ),(1211439019/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560960_4 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9997050305629/10000000000000:ℚ),(267963/50000000:ℚ),(74981/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560960_4_valid : cap_relativeHlawka320Band0BoxCap560960_4.Valid (2067/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560960_4) (p:=(2067/640:ℚ)) (caps:=![⟨(51656947/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(51656947/400000000000:ℚ),(1211439019/1000000000000:ℚ)⟩,⟨(1211439019/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1211439019/1000000000000:ℚ),(1211439019/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560960_5 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9997050305629/10000000000000:ℚ),(267963/50000000:ℚ),(63969/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560960_5_valid : cap_relativeHlawka320Band0BoxCap560960_5.Valid (2067/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560960_5) (p:=(2067/640:ℚ)) (caps:=![⟨(51656947/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(51656947/400000000000:ℚ),(51656947/400000000000:ℚ)⟩,⟨(1211439019/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1211439019/1000000000000:ℚ),(51656947/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560960_6 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(249852529413/250000000000:ℚ),(267939/50000000:ℚ),(267939/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560960_6_valid : cap_relativeHlawka320Band0BoxCap560960_6.Valid (2067/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560960_6) (p:=(2067/640:ℚ)) (caps:=![⟨(51656947/400000000000:ℚ),(51656947/400000000000:ℚ)⟩,⟨(51656947/400000000000:ℚ),(1211439019/1000000000000:ℚ)⟩,⟨(1211439019/1000000000000:ℚ),(51656947/400000000000:ℚ)⟩,⟨(1211439019/1000000000000:ℚ),(1211439019/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560960_7 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9972449597549/10000000000000:ℚ),(2997/1000000:ℚ),(2503983/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560960_7_valid : cap_relativeHlawka320Band0BoxCap560960_7.Valid (2067/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560960_7) (p:=(2067/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1211439019/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(113640823389/10000000000000:ℚ)⟩,⟨(1211439019/1000000000000:ℚ),(1211439019/1000000000000:ℚ)⟩,⟨(1211439019/1000000000000:ℚ),(113640823389/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560960_8 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000005629/10000000000000:ℚ),(5999/2000000:ℚ),(1401967/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560960_8_valid : cap_relativeHlawka320Band0BoxCap560960_8.Valid (2067/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560960_8) (p:=(2067/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(113640823389/10000000000000:ℚ)⟩,⟨(1211439019/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1211439019/1000000000000:ℚ),(113640823389/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560960_9 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9972449597549/10000000000000:ℚ),(2503983/100000000:ℚ),(700401/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560960_9_valid : cap_relativeHlawka320Band0BoxCap560960_9.Valid (2067/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560960_9) (p:=(2067/640:ℚ)) (caps:=![⟨(1211439019/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1211439019/1000000000000:ℚ),(113640823389/10000000000000:ℚ)⟩,⟨(113640823389/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113640823389/10000000000000:ℚ),(113640823389/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560960_10 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1401967/100000000:ℚ),(1401967/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560960_10_valid : cap_relativeHlawka320Band0BoxCap560960_10.Valid (2067/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560960_10) (p:=(2067/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(113640823389/10000000000000:ℚ)⟩,⟨(113640823389/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113640823389/10000000000000:ℚ),(113640823389/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band0BoxCap560960 : ChartReplay 128 96 11 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative517d160n128 (by decide) (517/357:ℚ) 11409579810613106099441408957779895640435872282506482905663230166531621215528248698271025452028254014437565082576219537940345886619326938817857013081470778288514188612085250894145350075995654832180050864929742089410356362026596943940779866708971700433141553503715994931624395370417143071590019362846860647418430176453184155040824827747776303627010255001943088892649062656444038950376807454477674207568451119704526147489636032928427131497511419121624575028284406003710874838980315467558797685515939270232253030843431315976265318614314921294335369367941030487943730541115110453476808083575689014735452820259441365969871411492163579664227505627550557764980964876808701574967557697292944674024149608338239238440569801669975015333738487646568944988643627893662965675536781388877328618897706916331144814096791520463523657572767995813530627238682623610343287345595933469147829224773151970752955919971680528013654076586285383838481216767789741710082287919537895596401082086737329713823387444746397835922533300590754442596375318888550221209273168662213680728946378265948872397256874217508687878630387686262369175140271177577926951761308220955625398275067585250526428773734564289593338038126860063298523388825132134484011186965137654380983887647864390935469498027024157478559003165099534565963498791881554946526696507648064230009998489618165213133102714994371163641323701453445495720066685227941834926112242113951019759661903344859712970324048401970496301893642106708438152234633743037593971122199837187979359489473928153240419836058092837909783170920357695557780195721976553077058168235305540756604252549173756229911147002330802458687717655597973575205185065190695246958125755290790892811638144184798886667557644189237247899556536253569192249286128986704066043723170498698059531472807025796247423236382414321902394535348145999783199233663828696912351788315387193610954621722948246988416761326011039340553411091199153907834234694066202146613650272574229419037753296108784743306963170082692331674257141549387865852020233561283130513517730229120572222296173807839459291059164087523517948407309240205360475361565903749841865185034937083799011109137351801274054812766253544441809991779666501404383525611437624815655122431815519477711701002321874347486698891118997565014550450954069081145829572322551732512557154955730268333995098614715788078180541867623749665207393166119021789574346443842061564369074052768594412615337995689770490168955143124375195591340030400840197292132690289210551235792409795832 j.val
  caps := ![cap_relativeHlawka320Band0BoxCap560960_0,cap_relativeHlawka320Band0BoxCap560960_1,cap_relativeHlawka320Band0BoxCap560960_2,cap_relativeHlawka320Band0BoxCap560960_3,cap_relativeHlawka320Band0BoxCap560960_4,cap_relativeHlawka320Band0BoxCap560960_5,cap_relativeHlawka320Band0BoxCap560960_6,cap_relativeHlawka320Band0BoxCap560960_7,cap_relativeHlawka320Band0BoxCap560960_8,cap_relativeHlawka320Band0BoxCap560960_9,cap_relativeHlawka320Band0BoxCap560960_10]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0BoxCap560960_0 : ReplayLeaf 96 11 := (decodeReplayLeaf 16 3507604076095435618369973540819401256713984257263928129895943348159221835081051455598554116793082544148593752105625578925480948708036862059328106529001818677069808594875941810290515174327303449608228736530706524612408568179424567461825788291358849 (-1391760475096312586975097/344500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560960_1 : ReplayLeaf 96 11 := (decodeReplayLeaf 16 3507630696059304161291405692781548019762375857046575525556260991790694919051722839146637287972573845314274448794259383208141944270336411363741480386212973304819302869959566255356017325003168645751430470093942933460769578604800160915607615962579073 (-1391771038142135171091699/344500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560960_2 : ReplayLeaf 96 11 := (decodeReplayLeaf 16 3507728267864247644498565381564336182705332537343685658908296368504632393307175726095854114252655909614607618670026039022416013227503368351761136930849668059863336932425774409939666431816842782272397730854185257993690062578908741029172906358386948 (-1391809739588325140975097/344500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560960_3 : ReplayLeaf 96 11 := (decodeReplayLeaf 16 3507488896564879810916454472525437293240315684939086013838970351342166431708721332085566604624418453530341002537210819583480012052435805175105317442638167631685327282889399540703394980028074014709525119783609201193700979413207798357859791863447683 (-1391714782176684513725097/344500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560960_4 : ReplayLeaf 96 11 := (decodeReplayLeaf 16 3507729752539336602737795251554920303380351439974050434876290591689161123575390506471464921264841133001228730129040383926244029827175952379538632174344608887290564145759138318005252573714177270757765776027156615198403833784953614724295691077857542 (-1391810325439988072049819/344500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560960_5 : ReplayLeaf 96 11 := (decodeReplayLeaf 16 3507592250788589174879399949748403264056815753120352606987090743466400579449690152356400730712353076222484760167437315782183059883561087463693400035186648328189824479474958014646645119863946535103149444276765930534537338600554673511556898997862531 (-695877887497456581591699/172250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560960_6 : ReplayLeaf 96 11 := (decodeReplayLeaf 16 3507735613098896105153274455564045574017041288402294991318109927973431393659927971313072821560671022444064157025690692606139569913181233671658838459095811479026719269278796502821168710022909504569351758015720449210305806251934265358513855988412678 (-695906329884164193645759/172250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560960_7 : ReplayLeaf 96 11 := (decodeReplayLeaf 16 3507617151654986948326830459547801507219565752582334025379829141974067948411923838300393399734526567507887228866042720316088871496604004875653031284974653229176185087207372765733644175030673136284820154380585306302938085469380467762835966916116611 (-695882825627572019916699/172250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560960_8 : ReplayLeaf 96 11 := (decodeReplayLeaf 16 3507513901619003021005692444650279616789916186705222637341252513012022682762383118119325046879063086015390740486330255893689514863873474559297750829819988535848240357278170426648734523197895962900855651460447715546530576541800693153457808502599942 (-695862343870901143020759/172250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560960_9 : ReplayLeaf 96 11 := (decodeReplayLeaf 16 3507633899831863531772916011362619524862584937558447377718609460158263075819945500043318471857696277916919105455173930262146180654829181392630869106818769716119999445702798140140260114771325355953871103047176064917672303361609500473134068625748230 (-2174644277363416313541/538281250000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560960_10 : ReplayLeaf 96 11 := (decodeReplayLeaf 16 3501502478232310555520211956130352836936644316567978761104909712316608515347316047799547186837722662135630894408082790613247546286512729998943526592008669398814508574956739294027132232444488694705751060522743339918644509064755481186607998011879682 (-1389339453932144832580617/344500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560960_11 : ReplayLeaf 96 11 := (decodeReplayLeaf 16 3503847040666478125279779100189670383608341371454399017140966771048155292975864841547505855792035594062864691307974403405686372215212597901707821659170123567269281068793860548120740643628504642480051615886779063236498922635036676238512745953276162 (-695134884114758284416699/172250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560960_12 : ReplayLeaf 96 11 := (decodeReplayLeaf 16 3506936415103411769014146668800265876873464266959433054557107157435287823684096462361225859945120852312337842854324208026341948803254029070153923863150700594624052639112880400890434610121322734695237263177088511984512956786557278968951763455901826 (-695747801400779639244459/172250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560960_13 : ReplayLeaf 96 11 := (decodeReplayLeaf 16 3506977022269430989649773095401082308963850922736442251759449669500374487415627694060384717898489647372179910762658819635838198497842518727739062694728290474753291538523469960508847133133689327222281960370304833808024644617513326887811242176721160 (-1391511667720686256480617/344500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560960_14 : ReplayLeaf 96 11 := (decodeReplayLeaf 16 3506923678153967516953955469974404968260314647524783368392825329905733079949875434260361537837686653684909774149628358519087363354565063565606698587066703544464739794570378306015097211735370099545829548903353038041544942993419142595797659225862408 (-1391490498325406167855749/344500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560960_15 : ReplayLeaf 96 11 := (decodeReplayLeaf 16 3507492855698449237795108895609728298343377487154154293938849004861924950853204339607885257208646930369884219706597982493470900985392576676147258499720989189211285150509785358484411602766309314458593973577716180242009952976481986865373814777061504 (-1391716339248898408780617/344500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560960_16 : ReplayLeaf 96 11 := (decodeReplayLeaf 16 3500880243088611338713110791410673239022916323833744867802625132181996283076929709348938538757782912602618566694488957418744008724546264633823604253156321789288983327917214370025639661060783667220018965883781707180228306127555022816836600592388224 (-1389092585752242806097219/344500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560960_17 : ReplayLeaf 96 11 := (decodeReplayLeaf 16 3503056933050044586210511735404615627629869074167489357520286436079700089975542438449213037269638926490827767167633812401191878407992897470675054655374311268623395655849792428073982813021700796582054329429053256312324843393498730877457233143312649 (-694978115042456160219459/172250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560960_18 : ReplayLeaf 96 11 := (decodeReplayLeaf 16 3503836100955299051444761603829379816243275159333110459923730569813472798328153765902826430237913700650724295361058223372770061318643826884217194112629631211866233202378607341535175789472514375296018188064419332003447733047773763218451713723302016 (-1390265406171158839786137/344500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560960_19 : ReplayLeaf 96 11 := (decodeReplayLeaf 16 3506065926656744212553197347071538312180227810941501785512866170842455182907876519213962858171859734004365234420316914667062937880087876932430024491924885843307927253206760757569540695415859149240638646065256350836117735771132892705316147608858889 (-27823004027982759850281/6890000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band0BoxCap560960 : ChartTree 96 11 :=
  .split 0 false
    (.split 2 false
      (.split 1 false
        (.split 0 true
          (.split 1 true
            (.split 2 true
              (.split 0 false
                (.split 1 true
                  (.leaf leaf_relativeHlawka320Band0BoxCap560960_0)
                  (.leaf leaf_relativeHlawka320Band0BoxCap560960_1))
                (.split 1 false
                  (.split 2 false
                    (.leaf leaf_relativeHlawka320Band0BoxCap560960_2)
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560960_3)
                      (.leaf leaf_relativeHlawka320Band0BoxCap560960_4)))
                  (.split 2 false
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560960_5)
                      (.leaf leaf_relativeHlawka320Band0BoxCap560960_6))
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560960_7)
                      (.split 2 true
                        (.leaf leaf_relativeHlawka320Band0BoxCap560960_8)
                        (.leaf leaf_relativeHlawka320Band0BoxCap560960_9))))))
              (.leaf leaf_relativeHlawka320Band0BoxCap560960_10))
            (.leaf leaf_relativeHlawka320Band0BoxCap560960_11))
          (.leaf leaf_relativeHlawka320Band0BoxCap560960_12))
        (.leaf leaf_relativeHlawka320Band0BoxCap560960_13))
      (.leaf leaf_relativeHlawka320Band0BoxCap560960_14))
    (.split 1 false
      (.split 2 false
        (.split 1 true
          (.split 2 true
            (.leaf leaf_relativeHlawka320Band0BoxCap560960_15)
            (.leaf leaf_relativeHlawka320Band0BoxCap560960_16))
          (.leaf leaf_relativeHlawka320Band0BoxCap560960_17))
        (.leaf leaf_relativeHlawka320Band0BoxCap560960_18))
      (.leaf leaf_relativeHlawka320Band0BoxCap560960_19))

private def supportIndex_relativeHlawka320Band0BoxCap560960 {n : ℕ} (start : ℕ) (h : start+n≤96)
    (j : Fin n) : Fin 96 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band0BoxCap560960_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560960.support (supportIndex_relativeHlawka320Band0BoxCap560960 0 (by decide) j)).witness).Valid supportGridRelative517d160n128 (517/357:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560960_through96 : ∀ j : Fin 32, ((model_relativeHlawka320Band0BoxCap560960.support (supportIndex_relativeHlawka320Band0BoxCap560960 64 (by decide) j)).witness).Valid supportGridRelative517d160n128 (517/357:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560960 : ∀ j, ((model_relativeHlawka320Band0BoxCap560960.support j).witness).Valid supportGridRelative517d160n128 (517/357:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560960 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560960_through64 a
    rwa [hEq] at hValid
  by_cases ht96 : j.val<96
  · let a : Fin 32 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560960 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560960_through96 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band0BoxCap560960_0_valid : leaf_relativeHlawka320Band0BoxCap560960_0.Valid model_relativeHlawka320Band0BoxCap560960 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560960) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560960_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560960_1_valid : leaf_relativeHlawka320Band0BoxCap560960_1.Valid model_relativeHlawka320Band0BoxCap560960 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560960) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560960_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560960_2_valid : leaf_relativeHlawka320Band0BoxCap560960_2.Valid model_relativeHlawka320Band0BoxCap560960 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560960) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560960_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560960_3_valid : leaf_relativeHlawka320Band0BoxCap560960_3.Valid model_relativeHlawka320Band0BoxCap560960 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560960) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560960_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560960_4_valid : leaf_relativeHlawka320Band0BoxCap560960_4.Valid model_relativeHlawka320Band0BoxCap560960 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560960) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560960_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560960_5_valid : leaf_relativeHlawka320Band0BoxCap560960_5.Valid model_relativeHlawka320Band0BoxCap560960 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560960) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560960_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560960_6_valid : leaf_relativeHlawka320Band0BoxCap560960_6.Valid model_relativeHlawka320Band0BoxCap560960 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560960) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560960_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560960_7_valid : leaf_relativeHlawka320Band0BoxCap560960_7.Valid model_relativeHlawka320Band0BoxCap560960 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560960) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560960_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560960_8_valid : leaf_relativeHlawka320Band0BoxCap560960_8.Valid model_relativeHlawka320Band0BoxCap560960 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560960) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560960_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560960_9_valid : leaf_relativeHlawka320Band0BoxCap560960_9.Valid model_relativeHlawka320Band0BoxCap560960 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560960) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560960_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560960_10_valid : leaf_relativeHlawka320Band0BoxCap560960_10.Valid model_relativeHlawka320Band0BoxCap560960 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560960) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560960_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560960_11_valid : leaf_relativeHlawka320Band0BoxCap560960_11.Valid model_relativeHlawka320Band0BoxCap560960 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560960) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560960_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560960_12_valid : leaf_relativeHlawka320Band0BoxCap560960_12.Valid model_relativeHlawka320Band0BoxCap560960 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560960) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560960_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560960_13_valid : leaf_relativeHlawka320Band0BoxCap560960_13.Valid model_relativeHlawka320Band0BoxCap560960 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560960) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560960_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560960_14_valid : leaf_relativeHlawka320Band0BoxCap560960_14.Valid model_relativeHlawka320Band0BoxCap560960 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560960) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560960_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560960_15_valid : leaf_relativeHlawka320Band0BoxCap560960_15.Valid model_relativeHlawka320Band0BoxCap560960 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560960) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560960_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560960_16_valid : leaf_relativeHlawka320Band0BoxCap560960_16.Valid model_relativeHlawka320Band0BoxCap560960 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560960) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560960_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560960_17_valid : leaf_relativeHlawka320Band0BoxCap560960_17.Valid model_relativeHlawka320Band0BoxCap560960 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560960) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560960_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560960_18_valid : leaf_relativeHlawka320Band0BoxCap560960_18.Valid model_relativeHlawka320Band0BoxCap560960 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560960) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560960_18 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560960_19_valid : leaf_relativeHlawka320Band0BoxCap560960_19.Valid model_relativeHlawka320Band0BoxCap560960 (((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560960) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560960_19 (by decide +kernel)

private theorem valid_relativeHlawka320Band0BoxCap560960 : tree_relativeHlawka320Band0BoxCap560960.Valid model_relativeHlawka320Band0BoxCap560960 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560960_0_valid,leaf_relativeHlawka320Band0BoxCap560960_1_valid⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560960_2_valid,⟨leaf_relativeHlawka320Band0BoxCap560960_3_valid,leaf_relativeHlawka320Band0BoxCap560960_4_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560960_5_valid,leaf_relativeHlawka320Band0BoxCap560960_6_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560960_7_valid,⟨leaf_relativeHlawka320Band0BoxCap560960_8_valid,leaf_relativeHlawka320Band0BoxCap560960_9_valid⟩⟩⟩⟩⟩,leaf_relativeHlawka320Band0BoxCap560960_10_valid⟩,leaf_relativeHlawka320Band0BoxCap560960_11_valid⟩,leaf_relativeHlawka320Band0BoxCap560960_12_valid⟩,leaf_relativeHlawka320Band0BoxCap560960_13_valid⟩,leaf_relativeHlawka320Band0BoxCap560960_14_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560960_15_valid,leaf_relativeHlawka320Band0BoxCap560960_16_valid⟩,leaf_relativeHlawka320Band0BoxCap560960_17_valid⟩,leaf_relativeHlawka320Band0BoxCap560960_18_valid⟩,leaf_relativeHlawka320Band0BoxCap560960_19_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band0BoxCap560960 (p : ℝ) (hpa : (2067/640 : ℝ)≤p) (hpb : p≤(517/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (40422289/34450000 : ℝ) (98451671/43062500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0BoxCap560960.orders model_relativeHlawka320Band0BoxCap560960.signs := by
    simpa only [model_relativeHlawka320Band0BoxCap560960,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0BoxCap560960.orders model_relativeHlawka320Band0BoxCap560960.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0BoxCap560960.orders model_relativeHlawka320Band0BoxCap560960.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0BoxCap560960.caps j).Valid (2067/640 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0BoxCap560960_0_valid
    · exact cap_relativeHlawka320Band0BoxCap560960_1_valid
    · exact cap_relativeHlawka320Band0BoxCap560960_2_valid
    · exact cap_relativeHlawka320Band0BoxCap560960_3_valid
    · exact cap_relativeHlawka320Band0BoxCap560960_4_valid
    · exact cap_relativeHlawka320Band0BoxCap560960_5_valid
    · exact cap_relativeHlawka320Band0BoxCap560960_6_valid
    · exact cap_relativeHlawka320Band0BoxCap560960_7_valid
    · exact cap_relativeHlawka320Band0BoxCap560960_8_valid
    · exact cap_relativeHlawka320Band0BoxCap560960_9_valid
    · exact cap_relativeHlawka320Band0BoxCap560960_10_valid
  have hExtra : model_relativeHlawka320Band0BoxCap560960.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0BoxCap560960.extra.bound := by
    simp only [model_relativeHlawka320Band0BoxCap560960,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0BoxCap560960.signs i (model_relativeHlawka320Band0BoxCap560960.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0BoxCap560960 p (2067/640 : ℝ) (517/160:ℚ) (517/357:ℚ) supportGridRelative517d160n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative517d160n128,support_relativeHlawka320Band0BoxCap560960,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0BoxCap560960 valid_relativeHlawka320Band0BoxCap560960
private def cap_relativeHlawka320Band0BoxCap560961_8 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9972449597549/10000000000000:ℚ),(2503983/100000000:ℚ),(2997/1000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560961_8_valid : cap_relativeHlawka320Band0BoxCap560961_8.Valid (2067/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560961_8) (p:=(2067/640:ℚ)) (caps:=![⟨(1211439019/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1211439019/1000000000000:ℚ),(1211439019/1000000000000:ℚ)⟩,⟨(113640823389/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113640823389/10000000000000:ℚ),(1211439019/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560961_9 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000005629/10000000000000:ℚ),(1401967/100000000:ℚ),(5999/2000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560961_9_valid : cap_relativeHlawka320Band0BoxCap560961_9.Valid (2067/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560961_9) (p:=(2067/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1211439019/1000000000000:ℚ)⟩,⟨(113640823389/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113640823389/10000000000000:ℚ),(1211439019/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560961_12 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9972449597549/10000000000000:ℚ),(700401/50000000:ℚ),(2503983/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560961_12_valid : cap_relativeHlawka320Band0BoxCap560961_12.Valid (2067/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560961_12) (p:=(2067/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1211439019/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(113640823389/10000000000000:ℚ)⟩,⟨(113640823389/10000000000000:ℚ),(1211439019/1000000000000:ℚ)⟩,⟨(113640823389/10000000000000:ℚ),(113640823389/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band0BoxCap560961 : ChartReplay 128 179 14 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative517d160n128 (by decide) (517/357:ℚ) 65689500545648699849327106563012236301565334801756904692901141161744892124419142281429337700356286067302255268562715295686195579676846852196534664512748968909868783935767056918700728756134464875614666903058972337011304482645713161345486400868503872662631384235944547920047251943147629012404701287840446865380315861411755323952547727338500876637891985043005521414693216545074188678539456435446447918037850107360100317321707009230492494711291804932903006950362825502122320538111932482204585270127324023465373349904897231028963062463535146554222519960825419786240677319354257853210240302907418759444302251920305250462054275032228176967017194756443356108110874418065670926639195347502119383461504273588259835775053458465105986846624512405837477350992751694574636157592458488908464552494603811374378867299113790456806861907408895790487192663262655853080941072502923404758078646133751523459504099874904380319158785007397092901527330070112869490066603811169604538343433166161999478095701086913819104797800207438786140560103929508169013196536177719734563563512447947025755737947530565224260093634741912880937933901693560807721925552430967890786524181063711644976954322760504623216080004604664166207978887276738096097395639164354976285742855781082525402159342294623597200389241181609278585599881668381543862528495604223248353865011313812592323314988026195904330180322157399110072023215218325921285776113522218595954357388259737107128938401700569604174051617523491480206311633410376892781257991485662916005205555555894882647743134755580357196898394714082089243788080089338710431266507244347531346072238630562959991283068765197043412058277825636608983365631751331479145395280123785718537564271162468423510732205948964808756711787397552946361113773276581591628190581085029785679323203236018560995446322182201587460081873420995528022675168255275880015961089698789262055501298622582947099858502990889275380507342587974767064343990350998366652486880469500559146774242998183658978252625710135617286641458525334279170917202044509744368288455383098471653926557804164743759648193323157406800206400480691301750673195011998946328363752057690456205394040814177359201451715774237353121669699717596882688426914554765987330721007997520016064915712333974820645912428294176116924995721215086181648980862540414537245817802386181245830071095457384898948912075391950673587167256483343744352051239234553269904621151008883025890322540844674092523403550443002491812612155311644494615029769837084753324836574318902631972819874326188568666396523597658928786081942576117935977643065520588699794999138952437666577077212903592484636855014453117344492253638795237649994761938987767691037417919583089371081179169139812478281299152215934804808430789404590286789343711888298142488481711192132228773392413425676263685249640920100338108077301841672651477550915634486020971485356085815086663028484676515225488860943926508894065636132392641681740340567577508496594598547478044791687660462959418274662180660440961083378803597927448989042849516711330879218034768471403871193828052392866854185149979102490957581586225705866293635956189101925402738927437915264835517734295459583989798961329691542046755254925206141412880043761983664206109709084466342724835689002351294613572169621558996197383877106148592185256390199037231126706545345550026701568910461384565341693341768850144174865229781520926711883748953575348013841264334223163433175584249421856458768222365917120080444736939109134804875379032974128043931937574680618543847250131917004037261390195506037229972642632312381468368036891526401777847622787892903094408544869458313972249305799059701379936738951021865256739829288187033934265019527810328167111595860938695766977908642372791864262053394143662301154578935435546841891961931112360074435771573151169040487439350539239002519968300644111007481691823837090603909818753776356605198082876372341712747432195499558226365826347949093741742154535145479987475735988786457137079073003825425565602782296059776879633434181600514047634637485516205266730607378065213111933112247847451379598959247201490583053333395131589923437758211830463970984125225413739907822647492495759408933740328221779193862262440246556034613310140853282994561713641921881069567947145669411210347478707052124276902426298692205916642931042399722842760689960045719975496518764653091150934604623455105574811289163104021896299043968851606497750588592891149878191163316294683077348509996242239512275545814976505568090002560936466199234803013440449147816450853445618801564915143474146661739419079602899717206819651311449879686331748793867359533842890534147185087498198020101163151525331427743067290814003423317223855609201 j.val
  caps := ![cap_relativeHlawka320Band0BoxCap560960_0,cap_relativeHlawka320Band0BoxCap560960_2,cap_relativeHlawka320Band0BoxCap560960_4,cap_relativeHlawka320Band0BoxCap560960_1,cap_relativeHlawka320Band0BoxCap560960_5,cap_relativeHlawka320Band0BoxCap560960_3,cap_relativeHlawka320Band0BoxCap560960_6,cap_relativeHlawka320Band0BoxCap560960_7,cap_relativeHlawka320Band0BoxCap560961_8,cap_relativeHlawka320Band0BoxCap560961_9,cap_relativeHlawka320Band0BoxCap560960_9,cap_relativeHlawka320Band0BoxCap560960_10,cap_relativeHlawka320Band0BoxCap560961_12,cap_relativeHlawka320Band0BoxCap560960_8]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0BoxCap560961_0 : ReplayLeaf 179 14 := (decodeReplayLeaf 16 3507611134813838471631972957722371483591349197640408656924734813004175815226850493838771193361668695612585200638717885245234685403265866721315429821869132392712104109157724198736270236706497733252316562953024406968315812475187019829544817607680129 (-695881628396178217641699/172250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560961_1 : ReplayLeaf 179 14 := (decodeReplayLeaf 16 3507633951925726085338165343642760144194295669977239364770185427211116327433213767598796624160977650016266993628515693497037779771712421940103842032546308290410068691820907333167599555057242359658687611514920688749316948414245730906176924372828289 (-1391772322204995603725097/344500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560961_2 : ReplayLeaf 179 14 := (decodeReplayLeaf 16 3507712535517694863175596609067254876916654686779223821372929217003404380975846620262026995229682581021286079705116861961107686931634618723508708660919416708290798984622091612556975228755864119548999777720772066825530402584032852973531035378503809 (-695901759758285746716699/172250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560961_3 : ReplayLeaf 179 14 := (decodeReplayLeaf 16 3507768770842540898512994066890297213855004507651291172417747026466697332791185321066682717400604999880634548222415694552071647282580053250578519538689428234448729145864755060704124117994401272799078484086265246222415370731739732899968614658126082 (-13918258103924753793/3445000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560961_4 : ReplayLeaf 179 14 := (decodeReplayLeaf 16 3507545340265176904905463970594766858662591725863993852283888569782263432633356426151694648996495019018673649524753289429447166094510886464958516532101275401729491558079635892199843451759545023972685071718168292896939040180423212883859147251183747 (-1391737159723235660525097/344500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560961_5 : ReplayLeaf 179 14 := (decodeReplayLeaf 16 3507740483875064078469225059587344952748881204507652470475391509679249431323008414252028108592124525069421691687592832613320472293083171388352655535352193030727865184073785715306202153281050972688652790763807945286134735024850419269150452335423750 (-695907299577580192095759/172250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560961_6 : ReplayLeaf 179 14 := (decodeReplayLeaf 16 3507673282792107862732764077419170656933867679543349464580878180313093013763193526860511203466437521972549649416853898934591331671263523118494013380580645134919079512831998237921422337530316956180229371023324381975931177113914849866947260903452803 (-1391787953569139704625097/344500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560961_7 : ReplayLeaf 179 14 := (decodeReplayLeaf 16 3507560994470935248645591021131868426462742131386314175348150833695897146040741215058729173090506970566503083436516810952595742030039407994598319452955035752874879488834712107952941009702035824018880622172371374562130748643560048929669309691769094 (-695871677228514673716699/172250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560961_8 : ReplayLeaf 179 14 := (decodeReplayLeaf 16 3507616370247045880197374614176550275886783845478359042347713033581043475430969977452974716591062754010171024823494391045447457214604217878346012169283138180444551153675519569638798792342774210059094202955686927232912105403364646235323162322710790 (-1391765346721430200707939/344500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560961_9 : ReplayLeaf 179 14 := (decodeReplayLeaf 16 3507473086077532976609065544974065256583994360835690932610755229990212988809011864323332742386804747112254564940009418735143635888194869576281119443478056069642416172908964548553886256036367586736342584179015225168621881398128323808821633599885443 (-1391708513006995028408301/344500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560961_10 : ReplayLeaf 179 14 := (decodeReplayLeaf 16 3507688832810140893315404815211371203356037890706143669785382511927286598641465497220414331965945550468642379061208712388189896672768646011714976513179746942641299775155507608817964081709233057127650906414406026554947337353445900098463247286136963 (-1391794117204253724249819/344500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560961_11 : ReplayLeaf 179 14 := (decodeReplayLeaf 16 3507573080247094948867454539744864826436968461709319282229252149335044494838759619198078792869507944469557977907766291422214537977295557645991215842694605339426274011780267045923191502323507732695553656655317104289020473971563671936545878641549443 (-1391748177143646098457939/344500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560961_12 : ReplayLeaf 179 14 := (decodeReplayLeaf 16 3507645073965424725014943976856423202037050754618417925163622965282848472169329587834845029170233518429339441505098342061595330886313954919413985890289258965541879627254421234322502383802616115836310832302744130355485167732625921724154890307154182 (-695888379434611506045759/172250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560961_13 : ReplayLeaf 179 14 := (decodeReplayLeaf 16 3507781716167435926545315416412157041483932603283796875079332326397718418974148760812920159547717620763917318788802119452633730240194607824632552425840527858069015970796128818071893506764284328158080078794122310224993580967163758619389150101680390 (-1391830940858218871457939/344500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560961_14 : ReplayLeaf 179 14 := (decodeReplayLeaf 16 3507724933857031146491393542032509918650289388187076004901053325520395497823518870947937090584386965123171394317158275873710631070252557863518396198107097932894484377834263935594424037656803045835282338616101567614831423076558185512150110138708230 (-34795210301690709253953/8612500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560961_15 : ReplayLeaf 179 14 := (decodeReplayLeaf 16 3502908074837217196660033456720260294311812338445998815861769300742896930512653687634427507816589635199412406324256422742946306300567263909489035683710201710872803592646891473486213303968538205865200974899976024622687733567205506635255771432136961 (-1389897163124392065580617/344500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560961_16 : ReplayLeaf 179 14 := (decodeReplayLeaf 16 3506980173948127687047687648342936986851275333245543291893085882261757609954565333764693793376035500308574976746937112325210743293562877990641315869479096688955935269625359955438065722333671286499160785872975045752476341088451843116394511845208321 (-695756464434883452294459/172250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560961_17 : ReplayLeaf 179 14 := (decodeReplayLeaf 16 3502442433844964213736458739036912675955697132076895746189577887502900956936275140733170839430235448440485302234572037793300739194759884459801233375952450260019833281629737914986746224279605124320034156532651141553542560630960469594628430382674177 (-1389712418512577009236137/344500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560961_18 : ReplayLeaf 179 14 := (decodeReplayLeaf 16 3507125099074316871827791763887140061166130398846811678329731646243681904415684813522003033495181278140732452879689238362840031317618905854435721402431196228795257142471490069967347567629143880560921519733554741087897755280268222962623574849585280 (-1391570416038709015780617/344500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560961_19 : ReplayLeaf 179 14 := (decodeReplayLeaf 16 3505897819761628353890320133606960350430318415109417871340744797473323608013424039311348209628566884711915310521963379365205856570255190441458068790831630821622889677601632197054716829474517251485647380833843291058986312076819461528867846696657024 (-695541732853489929594459/172250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560961_20 : ReplayLeaf 179 14 := (decodeReplayLeaf 16 3504510456008686609840217092920504894329765112488684137884217928515790519866834191186822084275130897487172210196352727816930770948243659399250204031608896470736373540166557809262307778535150139389282418453226128719673059683109735212911649600774272 (-1390532966425327115686137/344500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560961_21 : ReplayLeaf 179 14 := (decodeReplayLeaf 16 3507153464182588036891214290928798359794505220463648249571531852779520840475411944833354058900265355188952900725211023468787610721018648938454045424480706185340436226966006256538532209278951076669529989522135403793363863924937060015698014726435073 (-1391581663465512786730617/344500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560961_22 : ReplayLeaf 179 14 := (decodeReplayLeaf 16 3507026277016667368735216921632688046450536192420380300844064158739624407264052291354334759254085941930066328332817125710942063480698770546833233961248504285821395762855152984068185368747649206688202551379930426941070281814200988139108698740142344 (-695765607509408682069459/172250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560961_23 : ReplayLeaf 179 14 := (decodeReplayLeaf 16 3504650119654738386639154766727187044948716119225321989183003968528379089558346841647530320091197802797373582089379558671312799209003534388502520338975201206651217943064135612494178880778340127730764032403655324750277535150983383112203882545197321 (-27811767683042187280281/6890000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560961_24 : ReplayLeaf 179 14 := (decodeReplayLeaf 16 3507193368081459897950321733432462548672535569379909899460744264785121219504786000722183930356133226381339954130525513271981782155254339873537734437715253611157877293547931550984688027954917331425347845937822488928269479648168255708666999125598338 (-1391597540355979324480617/344500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560961_25 : ReplayLeaf 179 14 := (decodeReplayLeaf 16 3505677306440578064414047809417602291735974581760004902634620305023486047421156444674373468217173376714459722783145334967091726770770778892100059237235711674975441763070452515948520628846883580518962901156408292707708954348790452867208479646560386 (-1390995978043314724636137/344500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560961_26 : ReplayLeaf 179 14 := (decodeReplayLeaf 16 3505511856332462276747541442885423267727995363293257522427174015795597489835843155848113833258951606438770485470257339829616688182632425896163586079392392454733564717421883382254370354936840041973904846801429559151081733493023776827070456325525634 (-1390930291626682508386137/344500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560961_27 : ReplayLeaf 179 14 := (decodeReplayLeaf 16 3502608821642610412499342020269120047082879768011778437503313516925644397941947902368075948339479688184992921211939201826505416036420410366760047511980170663849411980054903006796862765133187346301728644882909405761650048157518544588252397593841794 (-1389778440071907350466831/344500000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band0BoxCap560961 : ChartTree 179 14 :=
  .split 0 true
    (.split 2 true
      (.split 1 false
        (.split 0 false
          (.split 2 false
            (.split 1 true
              (.split 0 false
                (.split 2 false
                  (.leaf leaf_relativeHlawka320Band0BoxCap560961_0)
                  (.split 1 false
                    (.leaf leaf_relativeHlawka320Band0BoxCap560961_1)
                    (.leaf leaf_relativeHlawka320Band0BoxCap560961_2)))
                (.split 2 false
                  (.split 1 true
                    (.leaf leaf_relativeHlawka320Band0BoxCap560961_3)
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560961_4)
                      (.leaf leaf_relativeHlawka320Band0BoxCap560961_5)))
                  (.split 1 false
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560961_6)
                      (.split 2 true
                        (.leaf leaf_relativeHlawka320Band0BoxCap560961_7)
                        (.leaf leaf_relativeHlawka320Band0BoxCap560961_8)))
                    (.split 0 true
                      (.split 1 true
                        (.leaf leaf_relativeHlawka320Band0BoxCap560961_9)
                        (.split 2 true
                          (.leaf leaf_relativeHlawka320Band0BoxCap560961_10)
                          (.leaf leaf_relativeHlawka320Band0BoxCap560961_11)))
                      (.split 1 true
                        (.leaf leaf_relativeHlawka320Band0BoxCap560961_12)
                        (.split 2 true
                          (.leaf leaf_relativeHlawka320Band0BoxCap560961_13)
                          (.leaf leaf_relativeHlawka320Band0BoxCap560961_14)))))))
              (.leaf leaf_relativeHlawka320Band0BoxCap560961_15))
            (.split 1 true
              (.leaf leaf_relativeHlawka320Band0BoxCap560961_16)
              (.leaf leaf_relativeHlawka320Band0BoxCap560961_17)))
          (.split 1 true
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band0BoxCap560961_18)
              (.leaf leaf_relativeHlawka320Band0BoxCap560961_19))
            (.leaf leaf_relativeHlawka320Band0BoxCap560961_20)))
        (.split 0 false
          (.leaf leaf_relativeHlawka320Band0BoxCap560961_21)
          (.leaf leaf_relativeHlawka320Band0BoxCap560961_22)))
      (.leaf leaf_relativeHlawka320Band0BoxCap560961_23))
    (.split 2 true
      (.split 1 false
        (.split 2 false
          (.leaf leaf_relativeHlawka320Band0BoxCap560961_24)
          (.leaf leaf_relativeHlawka320Band0BoxCap560961_25))
        (.leaf leaf_relativeHlawka320Band0BoxCap560961_26))
      (.leaf leaf_relativeHlawka320Band0BoxCap560961_27))

private def supportIndex_relativeHlawka320Band0BoxCap560961 {n : ℕ} (start : ℕ) (h : start+n≤179)
    (j : Fin n) : Fin 179 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band0BoxCap560961_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560961.support (supportIndex_relativeHlawka320Band0BoxCap560961 0 (by decide) j)).witness).Valid supportGridRelative517d160n128 (517/357:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560961_through128 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560961.support (supportIndex_relativeHlawka320Band0BoxCap560961 64 (by decide) j)).witness).Valid supportGridRelative517d160n128 (517/357:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560961_through179 : ∀ j : Fin 51, ((model_relativeHlawka320Band0BoxCap560961.support (supportIndex_relativeHlawka320Band0BoxCap560961 128 (by decide) j)).witness).Valid supportGridRelative517d160n128 (517/357:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560961 : ∀ j, ((model_relativeHlawka320Band0BoxCap560961.support j).witness).Valid supportGridRelative517d160n128 (517/357:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560961 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560961_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560961 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560961_through128 a
    rwa [hEq] at hValid
  by_cases ht179 : j.val<179
  · let a : Fin 51 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560961 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560961_through179 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band0BoxCap560961_0_valid : leaf_relativeHlawka320Band0BoxCap560961_0.Valid model_relativeHlawka320Band0BoxCap560961 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560961) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560961_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560961_1_valid : leaf_relativeHlawka320Band0BoxCap560961_1.Valid model_relativeHlawka320Band0BoxCap560961 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560961) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka320Band0BoxCap560961_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560961_2_valid : leaf_relativeHlawka320Band0BoxCap560961_2.Valid model_relativeHlawka320Band0BoxCap560961 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560961) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560961_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560961_3_valid : leaf_relativeHlawka320Band0BoxCap560961_3.Valid model_relativeHlawka320Band0BoxCap560961 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560961) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560961_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560961_4_valid : leaf_relativeHlawka320Band0BoxCap560961_4.Valid model_relativeHlawka320Band0BoxCap560961 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560961) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560961_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560961_5_valid : leaf_relativeHlawka320Band0BoxCap560961_5.Valid model_relativeHlawka320Band0BoxCap560961 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560961) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560961_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560961_6_valid : leaf_relativeHlawka320Band0BoxCap560961_6.Valid model_relativeHlawka320Band0BoxCap560961 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560961) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560961_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560961_7_valid : leaf_relativeHlawka320Band0BoxCap560961_7.Valid model_relativeHlawka320Band0BoxCap560961 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560961) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true true).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560961_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560961_8_valid : leaf_relativeHlawka320Band0BoxCap560961_8.Valid model_relativeHlawka320Band0BoxCap560961 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560961) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560961_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560961_9_valid : leaf_relativeHlawka320Band0BoxCap560961_9.Valid model_relativeHlawka320Band0BoxCap560961 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560961) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560961_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560961_10_valid : leaf_relativeHlawka320Band0BoxCap560961_10.Valid model_relativeHlawka320Band0BoxCap560961 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560961) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560961_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560961_11_valid : leaf_relativeHlawka320Band0BoxCap560961_11.Valid model_relativeHlawka320Band0BoxCap560961 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560961) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560961_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560961_12_valid : leaf_relativeHlawka320Band0BoxCap560961_12.Valid model_relativeHlawka320Band0BoxCap560961 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560961) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560961_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560961_13_valid : leaf_relativeHlawka320Band0BoxCap560961_13.Valid model_relativeHlawka320Band0BoxCap560961 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560961) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560961_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560961_14_valid : leaf_relativeHlawka320Band0BoxCap560961_14.Valid model_relativeHlawka320Band0BoxCap560961 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560961) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560961_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560961_15_valid : leaf_relativeHlawka320Band0BoxCap560961_15.Valid model_relativeHlawka320Band0BoxCap560961 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560961) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560961_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560961_16_valid : leaf_relativeHlawka320Band0BoxCap560961_16.Valid model_relativeHlawka320Band0BoxCap560961 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560961) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560961_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560961_17_valid : leaf_relativeHlawka320Band0BoxCap560961_17.Valid model_relativeHlawka320Band0BoxCap560961 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560961) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560961_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560961_18_valid : leaf_relativeHlawka320Band0BoxCap560961_18.Valid model_relativeHlawka320Band0BoxCap560961 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560961) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560961_18 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560961_19_valid : leaf_relativeHlawka320Band0BoxCap560961_19.Valid model_relativeHlawka320Band0BoxCap560961 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560961) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560961_19 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560961_20_valid : leaf_relativeHlawka320Band0BoxCap560961_20.Valid model_relativeHlawka320Band0BoxCap560961 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560961) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560961_20 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560961_21_valid : leaf_relativeHlawka320Band0BoxCap560961_21.Valid model_relativeHlawka320Band0BoxCap560961 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560961) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560961_21 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560961_22_valid : leaf_relativeHlawka320Band0BoxCap560961_22.Valid model_relativeHlawka320Band0BoxCap560961 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560961) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560961_22 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560961_23_valid : leaf_relativeHlawka320Band0BoxCap560961_23.Valid model_relativeHlawka320Band0BoxCap560961 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560961) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560961_23 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560961_24_valid : leaf_relativeHlawka320Band0BoxCap560961_24.Valid model_relativeHlawka320Band0BoxCap560961 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560961) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560961_24 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560961_25_valid : leaf_relativeHlawka320Band0BoxCap560961_25.Valid model_relativeHlawka320Band0BoxCap560961 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560961) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560961_25 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560961_26_valid : leaf_relativeHlawka320Band0BoxCap560961_26.Valid model_relativeHlawka320Band0BoxCap560961 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560961) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560961_26 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560961_27_valid : leaf_relativeHlawka320Band0BoxCap560961_27.Valid model_relativeHlawka320Band0BoxCap560961 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560961) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560961_27 (by decide +kernel)

private theorem valid_relativeHlawka320Band0BoxCap560961 : tree_relativeHlawka320Band0BoxCap560961.Valid model_relativeHlawka320Band0BoxCap560961 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560961_0_valid,⟨leaf_relativeHlawka320Band0BoxCap560961_1_valid,leaf_relativeHlawka320Band0BoxCap560961_2_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560961_3_valid,⟨leaf_relativeHlawka320Band0BoxCap560961_4_valid,leaf_relativeHlawka320Band0BoxCap560961_5_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560961_6_valid,⟨leaf_relativeHlawka320Band0BoxCap560961_7_valid,leaf_relativeHlawka320Band0BoxCap560961_8_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560961_9_valid,⟨leaf_relativeHlawka320Band0BoxCap560961_10_valid,leaf_relativeHlawka320Band0BoxCap560961_11_valid⟩⟩,⟨leaf_relativeHlawka320Band0BoxCap560961_12_valid,⟨leaf_relativeHlawka320Band0BoxCap560961_13_valid,leaf_relativeHlawka320Band0BoxCap560961_14_valid⟩⟩⟩⟩⟩⟩,leaf_relativeHlawka320Band0BoxCap560961_15_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560961_16_valid,leaf_relativeHlawka320Band0BoxCap560961_17_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560961_18_valid,leaf_relativeHlawka320Band0BoxCap560961_19_valid⟩,leaf_relativeHlawka320Band0BoxCap560961_20_valid⟩⟩,⟨leaf_relativeHlawka320Band0BoxCap560961_21_valid,leaf_relativeHlawka320Band0BoxCap560961_22_valid⟩⟩,leaf_relativeHlawka320Band0BoxCap560961_23_valid⟩,⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560961_24_valid,leaf_relativeHlawka320Band0BoxCap560961_25_valid⟩,leaf_relativeHlawka320Band0BoxCap560961_26_valid⟩,leaf_relativeHlawka320Band0BoxCap560961_27_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band0BoxCap560961 (p : ℝ) (hpa : (2067/640 : ℝ)≤p) (hpb : p≤(517/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (40422289/34450000 : ℝ) (98451671/43062500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0BoxCap560961.orders model_relativeHlawka320Band0BoxCap560961.signs := by
    simpa only [model_relativeHlawka320Band0BoxCap560961,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0BoxCap560961.orders model_relativeHlawka320Band0BoxCap560961.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0BoxCap560961.orders model_relativeHlawka320Band0BoxCap560961.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0BoxCap560961.caps j).Valid (2067/640 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0BoxCap560960_0_valid
    · exact cap_relativeHlawka320Band0BoxCap560960_2_valid
    · exact cap_relativeHlawka320Band0BoxCap560960_4_valid
    · exact cap_relativeHlawka320Band0BoxCap560960_1_valid
    · exact cap_relativeHlawka320Band0BoxCap560960_5_valid
    · exact cap_relativeHlawka320Band0BoxCap560960_3_valid
    · exact cap_relativeHlawka320Band0BoxCap560960_6_valid
    · exact cap_relativeHlawka320Band0BoxCap560960_7_valid
    · exact cap_relativeHlawka320Band0BoxCap560961_8_valid
    · exact cap_relativeHlawka320Band0BoxCap560961_9_valid
    · exact cap_relativeHlawka320Band0BoxCap560960_9_valid
    · exact cap_relativeHlawka320Band0BoxCap560960_10_valid
    · exact cap_relativeHlawka320Band0BoxCap560961_12_valid
    · exact cap_relativeHlawka320Band0BoxCap560960_8_valid
  have hExtra : model_relativeHlawka320Band0BoxCap560961.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0BoxCap560961.extra.bound := by
    simp only [model_relativeHlawka320Band0BoxCap560961,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0BoxCap560961.signs i (model_relativeHlawka320Band0BoxCap560961.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0BoxCap560961 p (2067/640 : ℝ) (517/160:ℚ) (517/357:ℚ) supportGridRelative517d160n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative517d160n128,support_relativeHlawka320Band0BoxCap560961,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0BoxCap560961 valid_relativeHlawka320Band0BoxCap560961
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (2067/640 : ℝ)≤p) (hb : p≤(517/160 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,1,0]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (40422289/34450000 : ℝ) (98451671/43062500 : ℝ) (709413/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320Band0BoxCap560960 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band0BoxCap560961 p ha hb X h he ht

#print axioms solution
