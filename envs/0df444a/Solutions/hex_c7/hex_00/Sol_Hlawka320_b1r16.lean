-- Prove2me | solution 1 for Hlawka320.b1r16
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T16:35:26.45562+00:00
-- url     : https://prove2.me/submissions/b93964cb-979c-4098-9fe6-ae72831b795e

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

def gridExponentsRelative131d40n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10225701506607, 10225701506610), (10452934532226, 10452934532229), (10681686027537, 10681686027540),
  (10911943248178, 10911943248181), (11143693743223, 11143693743226), (11376925344253, 11376925344256), (11611626154994, 11611626154997),
  (11847784541467, 11847784541470), (12085389122630, 12085389122633), (12324428761483, 12324428761486), (12564892556591, 12564892556594),
  (12806769834023, 12806769834026), (13050050139661, 13050050139664), (13294723231870, 13294723231873), (13540779074502, 13540779074505),
  (13788207830218, 13788207830221), (14036999854103, 14036999854106), (14287145687573, 14287145687576), (14538636052532, 14538636052535),
  (14791461845797, 14791461845800), (15045614133744, 15045614133747), (15301084147195, 15301084147198), (15557863276501, 15557863276504),
  (15815943066841, 15815943066844), (16075315213700, 16075315213703), (16335971558540, 16335971558543), (16597904084630, 16597904084633),
  (16861104913051, 16861104913054), (17125566298847, 17125566298850), (17391280627332, 17391280627335), (17658240410529, 17658240410532),
  (17926438283750, 17926438283753), (18195867002297, 18195867002300), (18466519438290, 18466519438293), (18738388577606, 18738388577609),
  (19011467516930, 19011467516933), (19285749460913, 19285749460916), (19561227719428, 19561227719431), (19837895704921, 19837895704924),
  (20115746929860, 20115746929863), (20394775004261, 20394775004264), (20674973633309, 20674973633312), (20956336615054, 20956336615057),
  (21238857838180, 21238857838183), (21522531279856, 21522531279859), (21807351003652, 21807351003655), (22093311157522, 22093311157525),
  (22380405971857, 22380405971860), (22668629757593, 22668629757596), (22957976904383, 22957976904386), (23248441878828, 23248441878831),
  (23540019222758, 23540019222761), (23832703551568, 23832703551571), (24126489552607, 24126489552610), (24421371983613, 24421371983616),
  (24717345671194, 24717345671197), (25014405509358, 25014405509361), (25312546458081, 25312546458084), (25611763541925, 25611763541928),
  (25912051848687, 25912051848690), (26213406528089, 26213406528092), (26515822790515, 26515822790518), (26819295905769, 26819295905772),
  (27123821201876, 27123821201879)
]

def supportGridRelative131d40n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative131d40n64[i.val]!⟩

theorem supportGridValidRelative131d40n64 : supportGridRelative131d40n64.Valid (131/91:ℚ) (131/91:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (13/4 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (475452570611/2000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (51394582311/312500000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (2475452570611/2000000000000 : ℝ) ^ (13/4 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2475452570611/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(13/4:ℚ)) ⟨2475452570611, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (14021889487007/10000000000000 : ℝ) ^ (13/4 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14021889487007/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(13/4:ℚ)) ⟨14021889487007, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (13/4 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(118099/100000:ℚ),(113283/50000:ℚ),(71317/100000:ℚ),(475452570611/2000000000000:ℚ),(51394582311/312500000000:ℚ)⟩
private def cap_relativeHlawka320Band1Box0160_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1250000000393/1250000000000:ℚ),(35719/12500000:ℚ),(35719/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1Box0160_0_valid : cap_relativeHlawka320Band1Box0160_0.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1Box0160_0) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1Box0160_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9973277506957/10000000000000:ℚ),(285523/100000000:ℚ),(9467/390625:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1Box0160_1_valid : cap_relativeHlawka320Band1Box0160_1.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1Box0160_1) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1Box0160_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9973277506957/10000000000000:ℚ),(9467/390625:ℚ),(285523/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1Box0160_2_valid : cap_relativeHlawka320Band1Box0160_2.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1Box0160_2) (p:=(13/4:ℚ)) (caps:=![⟨(11613350733/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1Box0160_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(35719/12500000:ℚ),(338663/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1Box0160_3_valid : cap_relativeHlawka320Band1Box0160_3.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1Box0160_3) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1Box0160_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(338663/25000000:ℚ),(35719/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1Box0160_4_valid : cap_relativeHlawka320Band1Box0160_4.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1Box0160_4) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1Box0160_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2493319376779/2500000000000:ℚ),(9467/390625:ℚ),(135357/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1Box0160_5_valid : cap_relativeHlawka320Band1Box0160_5.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1Box0160_5) (p:=(13/4:ℚ)) (caps:=![⟨(11613350733/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1Box0160_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2493319376779/2500000000000:ℚ),(135357/10000000:ℚ),(9467/390625:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1Box0160_6_valid : cap_relativeHlawka320Band1Box0160_6.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1Box0160_6) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1Box0160_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(155415633119/156250000000:ℚ),(2421617/100000000:ℚ),(2421617/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1Box0160_7_valid : cap_relativeHlawka320Band1Box0160_7.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1Box0160_7) (p:=(13/4:ℚ)) (caps:=![⟨(11613350733/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band1Box0160 : ChartReplay 64 78 8 where
  parameters := θ
  orders := ![![0,2,1],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative131d40n64 (by decide) (131/91:ℚ) 1193375753852558564238849605230861114259969924178965611972388856279275978077335657155046845042129429931498156031558639896899286897679067847877318495901132082738329319252914625953304736649934242292175263225600043123449979633821725174314793007662502563542547412803829820140196669287411907878607207317451579292905791110571288534979574014972608729330809653813443005512539030682427237455079256315852377400045018754934232275437218216408524478689739757603756248798294979651661607742898274931343229990309864170264211365503369448909625613718925804144586010449458603424499824764301950099663249678226274756316457777604270217149420953238587356273528444160040494262803791642966781416608024138229297819606326745299233508161395746021775569679328319393269024431269403574445346761179812129515235851037014464270163319940020560700596199984540989268485362271780883275379857198822540097542372546190250119389642432557575889572953683592115266923430237865298794652343772382550856196646350101672321467041716386910020742654701477436494661911326893907967142807878486509260860218208195618564491860329209619669798547466980042135091175379304401026559305181870530023289337016222009010433444297155504239732109965508795877375834803955339225974163454950684200912573727758014861204339740395824047734901727744801611069836652769483834843597064947506238056039579907661410824096987000923871047644504384330005672772944788604817051480452341375170689912103576049878632109252560930827510594340032893235623953257109916073278757594266626930247354093127845400943079103051936940249693667102348806752842116729131182296392794468288636218444023169701907060221843077805557274634963383292062812963320698243111377827616793053051031359677234505833436742824171876931562250180975095197844135814808837742453499232873424026875432284504362671159093373177462680542908130425038154420540296409757776835677054029243282704393883848436793638862299311871960210761723821866775621921053522935639984040192715693552246487776066726935677334149819499076723967545305486541210026093241863781339 j.val
  caps := ![cap_relativeHlawka320Band1Box0160_0,cap_relativeHlawka320Band1Box0160_1,cap_relativeHlawka320Band1Box0160_2,cap_relativeHlawka320Band1Box0160_3,cap_relativeHlawka320Band1Box0160_4,cap_relativeHlawka320Band1Box0160_5,cap_relativeHlawka320Band1Box0160_6,cap_relativeHlawka320Band1Box0160_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1Box0160_0 : ReplayLeaf 78 8 := (decodeReplayLeaf 16 3546840079552794728040725887484659376877123697105681012860204113550609541109113556856720345582290476278675335779105337079635808673324182100315611515413242662504623232011251245837444634337210912354566140372683481086647022045128265811946613482864771 (-638302203325407/156250000000000:ℚ) true)
private def leaf_relativeHlawka320Band1Box0160_1 : ReplayLeaf 78 8 := (decodeReplayLeaf 16 3532848241048789179909863110597830259380044630802743559315646673284592369621743859204662903871240263104220010554723299685895704248199529928876748773847200527917777828026739190118253386014287131478450046392234804186227941445690334503855796933386371 (-254313666258315171/62500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1Box0160_2 : ReplayLeaf 78 8 := (decodeReplayLeaf 16 3546839636754961294612856730724801923836296472530291156513040308456341356336829580385484364392526735898299886923634219668206982536456267113315554761062681531683888126783686336941243261644646324389011865017223382377725962180539850547805760561041537 (-2042566799311723911/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1Box0160_3 : ReplayLeaf 78 8 := (decodeReplayLeaf 16 3532847746157092989608068818202668912883009575693146675234879367820794982244979178964131970868595222527913235328394164068476083485457989911909456936274434500235257732247868809015135604359300401657012809366242828611235810015860626819991317730701441 (-2034509031378507429/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1Box0160_4 : ReplayLeaf 78 8 := (decodeReplayLeaf 16 3545979619174708062140396681135197804566434546879039451007016334795809068726254358997174890589233218147225734917439355872290391161243492651965436270320707004167581048061635172398951274007806810503467068616953260513880943203575660128024494504173699 (-1021035743849524359/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1Box0160_5 : ReplayLeaf 78 8 := (decodeReplayLeaf 16 3545979176376874628619122697888274295918479251418093539826363026837839070956843042370968487899290323944487577274729843522374514131818854959222390943287921307608875892045598429092129452383235265378325796172169497566940118223161299329390452280037505 (-2042071202231065971/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1Box0160_6 : ReplayLeaf 78 8 := (decodeReplayLeaf 16 3539543161961782356788774155651580970554640007172211364315883957300303679029119737854009829841859191397057942075020423058338527674427082628011474614586940641364060684611819215082837943458413091147115321098234962158989636350886271988368174735843457 (-20383648139340087/5000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1Box0160_7 : ReplayLeaf 78 8 := (decodeReplayLeaf 16 3546880087639392267796992442374145021801812752837432386804573559800477156061921396208686597493894855642708590580868169852272750396203673905995850829844497646558731155180307608085429260411838850219126649113964530025806722311261008791576446272880771 (-127661877513760749/31250000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1Box0160_8 : ReplayLeaf 78 8 := (decodeReplayLeaf 16 3535694936226069513656332570572293257272977673191503940067265548281634373877471131428205506487431619209544546179906347275332345492254713149965226247985418247057599457784160116857670032259600310448178000096605909293957813603074757441422090443673731 (-20361486945354819/5000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1Box0160_9 : ReplayLeaf 78 8 := (decodeReplayLeaf 16 3546879644841558834357920490016427112454206242436134069534396111701772195040954883789822311246744670275632433357054601246577269319564500569252080658059853372074583565528759115210357319249841323999945323386641439117213949634638844733272992440406145 (-2042589783646963671/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1Box0160_10 : ReplayLeaf 78 8 := (decodeReplayLeaf 16 3535694441334373323378036966103877992091960842134363404534445843517662752276559790376244964503807581922065270620837388871814152459616818949669895205465640655540468388639936073940632159804418580386479120415674316559870749545892961351329687731462273 (-1018074197409050121/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1Box0160_11 : ReplayLeaf 78 8 := (decodeReplayLeaf 16 3540111844614568268204583616742973191008590934654390436387951140104858924242882143549572270831653854463700402085250355506015597701577975360261315773522799588831194621171231491112811619322729914730973121645963557019252183665126587559581387785543809 (-2038692295886369181/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1Box0160_12 : ReplayLeaf 78 8 := (decodeReplayLeaf 16 3546842970762178183107419244433341908273975421556486478836644405313736061331784847954086083673214365384594648729105146640192227651978426609426077147636417306062749403537749792665742701952969968497187110821670732636584593399580215946410587251146880 (-255321086913665679/62500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1Box0160_13 : ReplayLeaf 78 8 := (decodeReplayLeaf 16 3532847746157092989608068818202668912883009575693146675234879367820794982244979178964131970868595222527913235328394164068476097819721788859142145777261735244559792104461828081920411416531583940787998679083310724523959944476620266588073231247536256 (-2034509043852995961/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1Box0160_14 : ReplayLeaf 78 8 := (decodeReplayLeaf 16 3545781532261574805171914154764299931140402735317971478271302722146136609317052884458810620278938843726642238327873255431583200201121489010838188192286641301879586544938616833571496253373110280587262873816051633314642127950228216175572638529429632 (-2041957404206441571/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1Box0160_15 : ReplayLeaf 78 8 := (decodeReplayLeaf 16 3547430693721801024813758340865916954103898258913534214762551048759045643981271150339886913279784337550788872604054408655738696221783648638418389883435423319647713211962722273946390969440291028028557761622297346466063061143579859791704298803659015 (-204290714115985533/50000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1Box0160_16 : ReplayLeaf 78 8 := (decodeReplayLeaf 16 3541149736689204787548687404879227268225162384689137843406157816011630366650581722507055811998323120240649672191463683705189802935314286932683712354571100218331688456833127606585557198504945067205553928896395893323972955562506970574059850243997959 (-2039290045171177827/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1Box0160_17 : ReplayLeaf 78 8 := (decodeReplayLeaf 16 3547237920382669422376201182429425987433119506352350160427832429608319104489606327538370259012430094377355097705092457323378187337678240162163085968223193920370221293510459766485301926373559863751267798959348891922021334521377929776099193386139911 (-2042796110523133323/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1Box0160_18 : ReplayLeaf 78 8 := (decodeReplayLeaf 16 3546194324030060231492332317821222036967175160454881764883476956606754020475131579112897629386440510542400930511212255359595476324459997353300397166345605448422397058774937949867942953171067487346211854898916146341539787372457197112655705717047557 (-2042195129963590323/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1Box0160_19 : ReplayLeaf 78 8 := (decodeReplayLeaf 16 3546920356195303519245884726262032548293784079387345935923797633192480049229979228605850454742261651937739089481417329157603150971695410027173929436450608556285495431731256076263214185463239059523178222941180613224844849699269107384110902778581120 (-510653304856060683/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1Box0160_20 : ReplayLeaf 78 8 := (decodeReplayLeaf 16 3536024976893565409265099374595089807633654859263773586003672196421386593394968914723937449224486445338566210855566739893280003012948606216525796584954515443112615083338501457548166578414411258086773148384234964472558971271991235580200598500036739 (-20363387548614291/5000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1Box0160_21 : ReplayLeaf 78 8 := (decodeReplayLeaf 16 3546214901105849492455222714366757919742182491788166500676345609274040938037826191190010714964158387021242159327925483304485513008907922858680087076161492285954814187910882272355348350129766946540041916768011311601037152650821309680365953303675143 (-2042206939488009669/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1Box0160_22 : ReplayLeaf 78 8 := (decodeReplayLeaf 16 3546130535095114808505851447726465294131118643040249264001168193673843859777921296378184528056957513204907765219147668246775321581041002541863061368533015651599437207108539590082856978096886270049123660397231907417446301749661956850114015344689415 (-1021079207269478133/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1Box0160_23 : ReplayLeaf 78 8 := (decodeReplayLeaf 16 3542473415694925066971699636223262304712376067638059732977167510622151300195374139859818529525889563591937715090180615154669895893631790412051443292957462236642802940553782252777826771076033935574610435501375557643901764847939526581694057435857159 (-4080104605608939/1000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1Box0160_24 : ReplayLeaf 78 8 := (decodeReplayLeaf 16 3545841283922157630139101612182818009054553226275510584790089174713426797225572236431685599484242047046844465760665105995178924729107803579270681028228526559936157167788052094909308627614460167018737210037714400722018860490468007484363107259875589 (-20419918136810013/5000000000000000:ℚ) true)

private def tree_relativeHlawka320Band1Box0160 : ChartTree 78 8 :=
  .split 0 false
    (.split 1 true
      (.split 2 false
        (.split 1 false
          (.split 0 true
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band1Box0160_0)
              (.leaf leaf_relativeHlawka320Band1Box0160_1))
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band1Box0160_2)
              (.leaf leaf_relativeHlawka320Band1Box0160_3)))
          (.split 0 true
            (.leaf leaf_relativeHlawka320Band1Box0160_4)
            (.leaf leaf_relativeHlawka320Band1Box0160_5)))
        (.leaf leaf_relativeHlawka320Band1Box0160_6))
      (.split 2 false
        (.split 0 true
          (.split 2 true
            (.leaf leaf_relativeHlawka320Band1Box0160_7)
            (.leaf leaf_relativeHlawka320Band1Box0160_8))
          (.split 2 true
            (.leaf leaf_relativeHlawka320Band1Box0160_9)
            (.leaf leaf_relativeHlawka320Band1Box0160_10)))
        (.leaf leaf_relativeHlawka320Band1Box0160_11)))
    (.split 1 false
      (.split 2 false
        (.split 0 true
          (.split 1 true
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band1Box0160_12)
              (.leaf leaf_relativeHlawka320Band1Box0160_13))
            (.leaf leaf_relativeHlawka320Band1Box0160_14))
          (.split 1 true
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band1Box0160_15)
              (.leaf leaf_relativeHlawka320Band1Box0160_16))
            (.leaf leaf_relativeHlawka320Band1Box0160_17)))
        (.leaf leaf_relativeHlawka320Band1Box0160_18))
      (.split 2 false
        (.split 0 true
          (.split 2 true
            (.leaf leaf_relativeHlawka320Band1Box0160_19)
            (.leaf leaf_relativeHlawka320Band1Box0160_20))
          (.split 2 true
            (.split 1 true
              (.leaf leaf_relativeHlawka320Band1Box0160_21)
              (.leaf leaf_relativeHlawka320Band1Box0160_22))
            (.leaf leaf_relativeHlawka320Band1Box0160_23)))
        (.leaf leaf_relativeHlawka320Band1Box0160_24)))

private def supportIndex_relativeHlawka320Band1Box0160 {n : ℕ} (start : ℕ) (h : start+n≤78)
    (j : Fin n) : Fin 78 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band1Box0160_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band1Box0160.support (supportIndex_relativeHlawka320Band1Box0160 0 (by decide) j)).witness).Valid supportGridRelative131d40n64 (131/91:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1Box0160_through78 : ∀ j : Fin 14, ((model_relativeHlawka320Band1Box0160.support (supportIndex_relativeHlawka320Band1Box0160 64 (by decide) j)).witness).Valid supportGridRelative131d40n64 (131/91:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1Box0160 : ∀ j, ((model_relativeHlawka320Band1Box0160.support j).witness).Valid supportGridRelative131d40n64 (131/91:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1Box0160 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band1Box0160_through64 a
    rwa [hEq] at hValid
  by_cases ht78 : j.val<78
  · let a : Fin 14 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1Box0160 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band1Box0160_through78 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band1Box0160_0_valid : leaf_relativeHlawka320Band1Box0160_0.Valid model_relativeHlawka320Band1Box0160 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1Box0160) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false) leaf_relativeHlawka320Band1Box0160_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1Box0160_1_valid : leaf_relativeHlawka320Band1Box0160_1.Valid model_relativeHlawka320Band1Box0160 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1Box0160) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka320Band1Box0160_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1Box0160_2_valid : leaf_relativeHlawka320Band1Box0160_2.Valid model_relativeHlawka320Band1Box0160 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1Box0160) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true false) leaf_relativeHlawka320Band1Box0160_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1Box0160_3_valid : leaf_relativeHlawka320Band1Box0160_3.Valid model_relativeHlawka320Band1Box0160 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1Box0160) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka320Band1Box0160_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1Box0160_4_valid : leaf_relativeHlawka320Band1Box0160_4.Valid model_relativeHlawka320Band1Box0160 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1Box0160) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false true).bisect 0 true false) leaf_relativeHlawka320Band1Box0160_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1Box0160_5_valid : leaf_relativeHlawka320Band1Box0160_5.Valid model_relativeHlawka320Band1Box0160 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1Box0160) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka320Band1Box0160_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1Box0160_6_valid : leaf_relativeHlawka320Band1Box0160_6.Valid model_relativeHlawka320Band1Box0160 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1Box0160) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka320Band1Box0160_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1Box0160_7_valid : leaf_relativeHlawka320Band1Box0160_7.Valid model_relativeHlawka320Band1Box0160 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true).bisect 2 false false).bisect 0 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1Box0160) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true).bisect 2 false false).bisect 0 true false).bisect 2 true false) leaf_relativeHlawka320Band1Box0160_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1Box0160_8_valid : leaf_relativeHlawka320Band1Box0160_8.Valid model_relativeHlawka320Band1Box0160 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true).bisect 2 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1Box0160) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true).bisect 2 false false).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka320Band1Box0160_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1Box0160_9_valid : leaf_relativeHlawka320Band1Box0160_9.Valid model_relativeHlawka320Band1Box0160 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true).bisect 2 false false).bisect 0 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1Box0160) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true).bisect 2 false false).bisect 0 true true).bisect 2 true false) leaf_relativeHlawka320Band1Box0160_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1Box0160_10_valid : leaf_relativeHlawka320Band1Box0160_10.Valid model_relativeHlawka320Band1Box0160 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true).bisect 2 false false).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1Box0160) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true).bisect 2 false false).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka320Band1Box0160_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1Box0160_11_valid : leaf_relativeHlawka320Band1Box0160_11.Valid model_relativeHlawka320Band1Box0160 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1Box0160) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true).bisect 2 false true) leaf_relativeHlawka320Band1Box0160_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1Box0160_12_valid : leaf_relativeHlawka320Band1Box0160_12.Valid model_relativeHlawka320Band1Box0160 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1Box0160) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false) leaf_relativeHlawka320Band1Box0160_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1Box0160_13_valid : leaf_relativeHlawka320Band1Box0160_13.Valid model_relativeHlawka320Band1Box0160 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1Box0160) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka320Band1Box0160_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1Box0160_14_valid : leaf_relativeHlawka320Band1Box0160_14.Valid model_relativeHlawka320Band1Box0160 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1Box0160) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka320Band1Box0160_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1Box0160_15_valid : leaf_relativeHlawka320Band1Box0160_15.Valid model_relativeHlawka320Band1Box0160 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1Box0160) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 1 true false).bisect 2 true false) leaf_relativeHlawka320Band1Box0160_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1Box0160_16_valid : leaf_relativeHlawka320Band1Box0160_16.Valid model_relativeHlawka320Band1Box0160 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1Box0160) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka320Band1Box0160_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1Box0160_17_valid : leaf_relativeHlawka320Band1Box0160_17.Valid model_relativeHlawka320Band1Box0160 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1Box0160) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 1 true true) leaf_relativeHlawka320Band1Box0160_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1Box0160_18_valid : leaf_relativeHlawka320Band1Box0160_18.Valid model_relativeHlawka320Band1Box0160 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1Box0160) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band1Box0160_18 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1Box0160_19_valid : leaf_relativeHlawka320Band1Box0160_19.Valid model_relativeHlawka320Band1Box0160 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1Box0160) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 2 true false) leaf_relativeHlawka320Band1Box0160_19 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1Box0160_20_valid : leaf_relativeHlawka320Band1Box0160_20.Valid model_relativeHlawka320Band1Box0160 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1Box0160) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka320Band1Box0160_20 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1Box0160_21_valid : leaf_relativeHlawka320Band1Box0160_21.Valid model_relativeHlawka320Band1Box0160 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1Box0160) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 true false) leaf_relativeHlawka320Band1Box0160_21 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1Box0160_22_valid : leaf_relativeHlawka320Band1Box0160_22.Valid model_relativeHlawka320Band1Box0160 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1Box0160) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka320Band1Box0160_22 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1Box0160_23_valid : leaf_relativeHlawka320Band1Box0160_23.Valid model_relativeHlawka320Band1Box0160 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1Box0160) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka320Band1Box0160_23 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1Box0160_24_valid : leaf_relativeHlawka320Band1Box0160_24.Valid model_relativeHlawka320Band1Box0160 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1Box0160) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka320Band1Box0160_24 (by decide +kernel)

private theorem valid_relativeHlawka320Band1Box0160 : tree_relativeHlawka320Band1Box0160.Valid model_relativeHlawka320Band1Box0160 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1Box0160_0_valid,leaf_relativeHlawka320Band1Box0160_1_valid⟩,⟨leaf_relativeHlawka320Band1Box0160_2_valid,leaf_relativeHlawka320Band1Box0160_3_valid⟩⟩,⟨leaf_relativeHlawka320Band1Box0160_4_valid,leaf_relativeHlawka320Band1Box0160_5_valid⟩⟩,leaf_relativeHlawka320Band1Box0160_6_valid⟩,⟨⟨⟨leaf_relativeHlawka320Band1Box0160_7_valid,leaf_relativeHlawka320Band1Box0160_8_valid⟩,⟨leaf_relativeHlawka320Band1Box0160_9_valid,leaf_relativeHlawka320Band1Box0160_10_valid⟩⟩,leaf_relativeHlawka320Band1Box0160_11_valid⟩⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1Box0160_12_valid,leaf_relativeHlawka320Band1Box0160_13_valid⟩,leaf_relativeHlawka320Band1Box0160_14_valid⟩,⟨⟨leaf_relativeHlawka320Band1Box0160_15_valid,leaf_relativeHlawka320Band1Box0160_16_valid⟩,leaf_relativeHlawka320Band1Box0160_17_valid⟩⟩,leaf_relativeHlawka320Band1Box0160_18_valid⟩,⟨⟨⟨leaf_relativeHlawka320Band1Box0160_19_valid,leaf_relativeHlawka320Band1Box0160_20_valid⟩,⟨⟨leaf_relativeHlawka320Band1Box0160_21_valid,leaf_relativeHlawka320Band1Box0160_22_valid⟩,leaf_relativeHlawka320Band1Box0160_23_valid⟩⟩,leaf_relativeHlawka320Band1Box0160_24_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band1Box0160 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(131/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1Box0160.orders model_relativeHlawka320Band1Box0160.signs := by
    simpa only [model_relativeHlawka320Band1Box0160,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1Box0160.orders model_relativeHlawka320Band1Box0160.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1Box0160.orders model_relativeHlawka320Band1Box0160.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1Box0160.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1Box0160_0_valid
    · exact cap_relativeHlawka320Band1Box0160_1_valid
    · exact cap_relativeHlawka320Band1Box0160_2_valid
    · exact cap_relativeHlawka320Band1Box0160_3_valid
    · exact cap_relativeHlawka320Band1Box0160_4_valid
    · exact cap_relativeHlawka320Band1Box0160_5_valid
    · exact cap_relativeHlawka320Band1Box0160_6_valid
    · exact cap_relativeHlawka320Band1Box0160_7_valid
  have hExtra : model_relativeHlawka320Band1Box0160.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1Box0160.extra.bound := by
    simp only [model_relativeHlawka320Band1Box0160,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1Box0160.signs i (model_relativeHlawka320Band1Box0160.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1Box0160 p (13/4 : ℝ) (131/40:ℚ) (131/91:ℚ) supportGridRelative131d40n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative131d40n64,support_relativeHlawka320Band1Box0160,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1Box0160 valid_relativeHlawka320Band1Box0160
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (13/4 : ℝ)≤p) (hb : p≤(131/40 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,2,0],![2,1,0]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320Band1Box0160 p ha hb X h he ht

#print axioms solution
