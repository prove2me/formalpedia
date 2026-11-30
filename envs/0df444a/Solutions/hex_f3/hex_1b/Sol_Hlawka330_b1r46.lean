-- Prove2me | solution 1 for Hlawka330.b1r46
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:43:25.251937+00:00
-- url     : https://prove2.me/submissions/f387b87e-3ad7-47be-9f92-1c66b47d11b5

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

def gridExponentsRelative541d160n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10222592521713, 10222592521716), (10446627854559, 10446627854562), (10672093276729, 10672093276732),
  (10898976367410, 10898976367413), (11127264995328, 11127264995331), (11356947307883, 11356947307886), (11588011720853, 11588011720856),
  (11820446908601, 11820446908604), (12054241794788, 12054241794791), (12289385543533, 12289385543536), (12525867551004, 12525867551007),
  (12763677437411, 12763677437414), (13002805039380, 13002805039383), (13243240402681, 13243240402684), (13484973775287, 13484973775290),
  (13727995600757, 13727995600760), (13972296511907, 13972296511910), (14217867324766, 14217867324769), (14464699032798, 14464699032801),
  (14712782801370, 14712782801373), (14962109962458, 14962109962461), (15212672009579, 15212672009582), (15464460592928, 15464460592931),
  (15717467514726, 15717467514729), (15971684724745, 15971684724748), (16227104316027, 16227104316030), (16483718520761, 16483718520764),
  (16741519706330, 16741519706333), (17000500371514, 17000500371517), (17260653142832, 17260653142835), (17521970771028, 17521970771031),
  (17784446127693, 17784446127696), (18048072202006, 18048072202009), (18312842097602, 18312842097605), (18578749029550, 18578749029553),
  (18845786321443, 18845786321446), (19113947402593, 19113947402596), (19383225805324, 19383225805327), (19653615162359, 19653615162362),
  (19925109204305, 19925109204308), (20197701757213, 20197701757216), (20471386740231, 20471386740234), (20746158163334, 20746158163337),
  (21022010125129, 21022010125132), (21298936810734, 21298936810737), (21576932489722, 21576932489725), (21855991514144, 21855991514147),
  (22136108316601, 22136108316604), (22417277408387, 22417277408390), (22699493377691, 22699493377694), (22982750887852, 22982750887855),
  (23267044675667, 23267044675670), (23552369549759, 23552369549762), (23838720388988, 23838720388991), (24126092140910, 24126092140913),
  (24414479820290, 24414479820293), (24703878507649, 24703878507652), (24994283347864, 24994283347867), (25285689548802, 25285689548805),
  (25578092379995, 25578092379998), (25871487171360, 25871487171363), (26165869311945, 26165869311948), (26461234248718, 26461234248721),
  (26757577485389, 26757577485392)
]

def supportGridRelative541d160n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative541d160n64[i.val]!⟩

theorem supportGridValidRelative541d160n64 : supportGridRelative541d160n64.Valid (541/381:ℚ) (541/381:ℚ) := by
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
private def cap_relativeHlawka330Band1Box0460_0 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2000000000361/2000000000000:ℚ),(40919/100000000:ℚ),(212203/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0460_0_valid : cap_relativeHlawka330Band1Box0460_0.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0460_0) (p:=(27/8:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(431583729/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(431583729/5000000000000:ℚ),(895511761/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0460_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(212203/100000000:ℚ),(212203/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0460_1_valid : cap_relativeHlawka330Band1Box0460_1.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0460_1) (p:=(27/8:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(895511761/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0460_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1999571791611/2000000000000:ℚ),(191743/50000000:ℚ),(21219/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0460_2_valid : cap_relativeHlawka330Band1Box0460_2.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0460_2) (p:=(27/8:ℚ)) (caps:=![⟨(431583729/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(431583729/5000000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(895511761/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0460_3 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(1999571791611/2000000000000:ℚ),(191743/50000000:ℚ),(40917/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0460_3_valid : cap_relativeHlawka330Band1Box0460_3.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0460_3) (p:=(27/8:ℚ)) (caps:=![⟨(431583729/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(431583729/5000000000000:ℚ),(431583729/5000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(431583729/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0460_4 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(2498929547019/2500000000000:ℚ),(383463/100000000:ℚ),(383463/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0460_4_valid : cap_relativeHlawka330Band1Box0460_4.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0460_4) (p:=(27/8:ℚ)) (caps:=![⟨(431583729/5000000000000:ℚ),(431583729/5000000000000:ℚ)⟩,⟨(431583729/5000000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(431583729/5000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(895511761/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0460_5 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9977866633087/10000000000000:ℚ),(212069/100000000:ℚ),(247859/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0460_5_valid : cap_relativeHlawka330Band1Box0460_5.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0460_5) (p:=(27/8:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4645340293/500000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(4645340293/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0460_6 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000002027/10000000000000:ℚ),(212203/100000000:ℚ),(1097537/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0460_6_valid : cap_relativeHlawka330Band1Box0460_6.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0460_6) (p:=(27/8:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4645340293/500000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(4645340293/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0460_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9977866636381/10000000000000:ℚ),(247859/12500000:ℚ),(1096849/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0460_7_valid : cap_relativeHlawka330Band1Box0460_7.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0460_7) (p:=(27/8:ℚ)) (caps:=![⟨(895511761/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(4645340293/500000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(4645340293/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0460_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000002027/10000000000000:ℚ),(1097537/100000000:ℚ),(1097537/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0460_8_valid : cap_relativeHlawka330Band1Box0460_8.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0460_8) (p:=(27/8:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4645340293/500000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(4645340293/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0460 : ChartReplay 64 59 9 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative541d160n64 (by decide) (541/381:ℚ) 1513220983524997866706777999016867661533826272186551586905953634814216328215262937230552096553297729441085996415219380795983228234179960951965870953312028674841569097037584040579040586909216582856353024930750345231145242011986737328028229376210056621915699757932562566975670284102341201683563458308770674774934479216538368255461284802367597643828176196179778116026227655676263439513260413721882071896272387153197604820704985339530955017764170352579137378803251577467515307920805390291170692373819450034660565859228735896717880466454600603126905667407159583612900529797816191710658902082603834034361525247075776422541545479437179691309732136966911091653003135865030816935302857373355170073047918747256460319601163981335105430579452021808725960425305192161630744592771899580178816069538511335944598194125056853369600453157226094680149070784438357171059738802842601128475108021139681723310716746218281147524221806152874482613118446109820511721419566330849130939462319759069978462816694074430434908688042774539209235130244016757967273602733656233776679394909521482964140447813266381279688414108790282590882867799134890583183767277553899180264564725903500497518957920575366847976386518945367794132675143069937113298414130130196256111259972188145413071667617035742060505509852344850042484142845444156162413117068535677701454743544063476551496720250762666946021487412751022944255103645887317230175036041821573542536561854950292176330985762713915174943318781423419682828243051156101086526038980038661092015517587151916724544383583885985 j.val
  caps := ![cap_relativeHlawka330Band1Box0460_0,cap_relativeHlawka330Band1Box0460_1,cap_relativeHlawka330Band1Box0460_2,cap_relativeHlawka330Band1Box0460_3,cap_relativeHlawka330Band1Box0460_4,cap_relativeHlawka330Band1Box0460_5,cap_relativeHlawka330Band1Box0460_6,cap_relativeHlawka330Band1Box0460_7,cap_relativeHlawka330Band1Box0460_8]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0460_0 : ReplayLeaf 59 9 := (decodeReplayLeaf 16 3783375675548391134999448478476125455506556734843114081231018756000756504266471806153828463288121994855217337985747108527552291813256801903357410090963995110941115856913782323409377285542557932180453704268678728981311027278249489370117064330936449 (-218967792900965565640601/50250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0460_1 : ReplayLeaf 59 9 := (decodeReplayLeaf 16 3783465823977891764493536105860809300491182939681570902243725024328186525187883610558961209482597127213546907551492039407197914011250492692805713165222180871993303815088577368627911887948144766191261569093505167243960470241820822436267968309965058 (-218973011696704793587703/50250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0460_2 : ReplayLeaf 59 9 := (decodeReplayLeaf 16 3783376118346224661544914176532170565806765288035257698386244289288136477933292567262787928579804462972976295801455102152401904345898955687342363113553252331369231932992223647639535597519939269134311328904884148904929974751249203836935131777937666 (-43793563797339082008211/10050000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0460_3 : ReplayLeaf 59 9 := (decodeReplayLeaf 16 3783086580657022037473315721816448711204061133333594222590747660335143721366461829588007673181612084646516064483246098055504020654272339990340360329863669309976579920339339428129310560999953817816796359374628238739616286873587684793887506784338051 (-43790212224969855873211/10050000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0460_4 : ReplayLeaf 59 9 := (decodeReplayLeaf 16 3783411984970732953630417616612234020159373875713627231309784353206439532761399751145134277302883928126803469889335289090266930594678685708868344927136180921487480297763078199645709401917451528767316445000766475107051274610571314977905432918962436 (-437939789901754211639731/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0460_5 : ReplayLeaf 59 9 := (decodeReplayLeaf 16 3778048088298108205282362428930037427245674591532642115270363850752008228354353921943549739557107203778123197014249118007780747434929599524172874058314993681255696020830090082740702194266359239095548150222457334708510162152776492789011805415878913 (-6833107790591912590717/1570312500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0460_6 : ReplayLeaf 59 9 := (decodeReplayLeaf 16 3777758524561974415989637955025389276580771740168311155394456413469972585314703395998311305047522633772351755563234537326771691215847350341317424437173793469719779161193508298474676368270199535308775819714148443224779857378677426012067370014028033 (-87457076815832979055823/20100000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0460_7 : ReplayLeaf 59 9 := (decodeReplayLeaf 16 3782533630350788903429450912355352991363009396434761536507981071293174545103831372091737782044333716859821272580177980843726287531838293437152824854178254295844854716782480864914444464388749782290533923011990209407185130909420517003784128208576642 (-437838110086522208236741/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0460_8 : ReplayLeaf 59 9 := (decodeReplayLeaf 16 3781059452175563657570433941923716972669808974297094141518273016636216853029839778270346393949496150107618882197166294997431528275166423586096526087945856395697090201148334317343237456600229428205103647394558524145639415124724336724172553758126342 (-54708434438625399450401/12562500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0460_9 : ReplayLeaf 59 9 := (decodeReplayLeaf 16 3783096426397082986161798274832370943927354931854881951507992257522277312201604208235641828884047180423219636056087998779720474902986390132040320115619877528967050471771786857805572340131981720061898207973628749327434519553951132018137831535227142 (-437903262127706215429981/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0460_10 : ReplayLeaf 59 9 := (decodeReplayLeaf 16 3783118644429548440353890886169354530514862839235383414182156968293053208904220208570882506722355403406137116244714476484801421445211164522554027509612548074761676158214674903496726528955051907955715992134698311119085054330917544221898434883948672 (-437905835511722421015601/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0460_11 : ReplayLeaf 59 9 := (decodeReplayLeaf 16 3777613859905098685322127591082928473048997679437453061804300631681773403891577419177559261018782054312941638383542984092036355374191227609738936225086983362097997696800074766024684961903994103140570338679407829715732783299157420969949605402251392 (-437268632040789102379981/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0460_12 : ReplayLeaf 59 9 := (decodeReplayLeaf 16 3779708502032689328361407645980877373704299401579912682397772768574265610970145988915474037119787931869617240763751235277487833925518737023772056866797253189838713486980944038545113448378232142613509291093642760188355083391339371765869998417326343 (-109377775307917428892567/25125000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0460_13 : ReplayLeaf 59 9 := (decodeReplayLeaf 16 3780160286057448849282577999259345944473832659052330990281263633435956136840929681668584981804615430212420372043868839900953715080165758451064085806107361454621389860030767565805953353541942297583895611820301460112216935869020731995419966747058304 (-437563395214540417783189/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0460_14 : ReplayLeaf 59 9 := (decodeReplayLeaf 16 3782340440260754983617040831483690470853880361671676294579684895253568951230023994137863028386157578596954181426651122265548597712072048171743332198814557753121612269595890091658882831190042961815777284304411056409584486110185878211724395800899847 (-54726969231821738775401/12562500000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0460 : ChartTree 59 9 :=
  .split 0 false
    (.split 1 false
      (.split 2 false
        (.split 0 true
          (.split 2 true
            (.split 1 true
              (.split 0 false
                (.leaf leaf_relativeHlawka330Band1Box0460_0)
                (.split 1 false
                  (.leaf leaf_relativeHlawka330Band1Box0460_1)
                  (.split 2 false
                    (.leaf leaf_relativeHlawka330Band1Box0460_2)
                    (.split 0 true
                      (.leaf leaf_relativeHlawka330Band1Box0460_3)
                      (.leaf leaf_relativeHlawka330Band1Box0460_4)))))
              (.leaf leaf_relativeHlawka330Band1Box0460_5))
            (.leaf leaf_relativeHlawka330Band1Box0460_6))
          (.leaf leaf_relativeHlawka330Band1Box0460_7))
        (.leaf leaf_relativeHlawka330Band1Box0460_8))
      (.leaf leaf_relativeHlawka330Band1Box0460_9))
    (.split 1 false
      (.split 2 false
        (.split 1 true
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band1Box0460_10)
            (.leaf leaf_relativeHlawka330Band1Box0460_11))
          (.leaf leaf_relativeHlawka330Band1Box0460_12))
        (.leaf leaf_relativeHlawka330Band1Box0460_13))
      (.leaf leaf_relativeHlawka330Band1Box0460_14))

private theorem support_relativeHlawka330Band1Box0460 : ∀ j, ((model_relativeHlawka330Band1Box0460.support j).witness).Valid supportGridRelative541d160n64 (541/381:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka330Band1Box0460_0_valid : leaf_relativeHlawka330Band1Box0460_0.Valid model_relativeHlawka330Band1Box0460 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0460) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka330Band1Box0460_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0460_1_valid : leaf_relativeHlawka330Band1Box0460_1.Valid model_relativeHlawka330Band1Box0460 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0460) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false) leaf_relativeHlawka330Band1Box0460_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0460_2_valid : leaf_relativeHlawka330Band1Box0460_2.Valid model_relativeHlawka330Band1Box0460 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0460) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band1Box0460_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0460_3_valid : leaf_relativeHlawka330Band1Box0460_3.Valid model_relativeHlawka330Band1Box0460 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0460) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka330Band1Box0460_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0460_4_valid : leaf_relativeHlawka330Band1Box0460_4.Valid model_relativeHlawka330Band1Box0460 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0460) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka330Band1Box0460_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0460_5_valid : leaf_relativeHlawka330Band1Box0460_5.Valid model_relativeHlawka330Band1Box0460 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0460) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka330Band1Box0460_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0460_6_valid : leaf_relativeHlawka330Band1Box0460_6.Valid model_relativeHlawka330Band1Box0460 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0460) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka330Band1Box0460_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0460_7_valid : leaf_relativeHlawka330Band1Box0460_7.Valid model_relativeHlawka330Band1Box0460 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0460) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band1Box0460_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0460_8_valid : leaf_relativeHlawka330Band1Box0460_8.Valid model_relativeHlawka330Band1Box0460 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0460) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0460_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0460_9_valid : leaf_relativeHlawka330Band1Box0460_9.Valid model_relativeHlawka330Band1Box0460 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0460) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true) leaf_relativeHlawka330Band1Box0460_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0460_10_valid : leaf_relativeHlawka330Band1Box0460_10.Valid model_relativeHlawka330Band1Box0460 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0460) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false) leaf_relativeHlawka330Band1Box0460_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0460_11_valid : leaf_relativeHlawka330Band1Box0460_11.Valid model_relativeHlawka330Band1Box0460 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0460) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band1Box0460_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0460_12_valid : leaf_relativeHlawka330Band1Box0460_12.Valid model_relativeHlawka330Band1Box0460 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0460) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band1Box0460_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0460_13_valid : leaf_relativeHlawka330Band1Box0460_13.Valid model_relativeHlawka330Band1Box0460 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0460) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0460_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0460_14_valid : leaf_relativeHlawka330Band1Box0460_14.Valid model_relativeHlawka330Band1Box0460 (((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0460) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true) leaf_relativeHlawka330Band1Box0460_14 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0460 : tree_relativeHlawka330Band1Box0460.Valid model_relativeHlawka330Band1Box0460 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0460_0_valid,⟨leaf_relativeHlawka330Band1Box0460_1_valid,⟨leaf_relativeHlawka330Band1Box0460_2_valid,⟨leaf_relativeHlawka330Band1Box0460_3_valid,leaf_relativeHlawka330Band1Box0460_4_valid⟩⟩⟩⟩,leaf_relativeHlawka330Band1Box0460_5_valid⟩,leaf_relativeHlawka330Band1Box0460_6_valid⟩,leaf_relativeHlawka330Band1Box0460_7_valid⟩,leaf_relativeHlawka330Band1Box0460_8_valid⟩,leaf_relativeHlawka330Band1Box0460_9_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0460_10_valid,leaf_relativeHlawka330Band1Box0460_11_valid⟩,leaf_relativeHlawka330Band1Box0460_12_valid⟩,leaf_relativeHlawka330Band1Box0460_13_valid⟩,leaf_relativeHlawka330Band1Box0460_14_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0460 (p : ℝ) (hpa : (27/8 : ℝ)≤p) (hpb : p≤(541/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (13864681/11306250 : ℝ) (54502873/25125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0460.orders model_relativeHlawka330Band1Box0460.signs := by
    simpa only [model_relativeHlawka330Band1Box0460,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0460.orders model_relativeHlawka330Band1Box0460.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0460.orders model_relativeHlawka330Band1Box0460.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0460.caps j).Valid (27/8 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0460_0_valid
    · exact cap_relativeHlawka330Band1Box0460_1_valid
    · exact cap_relativeHlawka330Band1Box0460_2_valid
    · exact cap_relativeHlawka330Band1Box0460_3_valid
    · exact cap_relativeHlawka330Band1Box0460_4_valid
    · exact cap_relativeHlawka330Band1Box0460_5_valid
    · exact cap_relativeHlawka330Band1Box0460_6_valid
    · exact cap_relativeHlawka330Band1Box0460_7_valid
    · exact cap_relativeHlawka330Band1Box0460_8_valid
  have hExtra : model_relativeHlawka330Band1Box0460.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0460.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0460,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0460.signs i (model_relativeHlawka330Band1Box0460.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0460 p (27/8 : ℝ) (541/160:ℚ) (541/381:ℚ) supportGridRelative541d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative541d160n64,support_relativeHlawka330Band1Box0460,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0460 valid_relativeHlawka330Band1Box0460
private def cap_relativeHlawka330Band1Box0461_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9977866633087/10000000000000:ℚ),(247859/12500000:ℚ),(212069/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0461_2_valid : cap_relativeHlawka330Band1Box0461_2.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0461_2) (p:=(27/8:ℚ)) (caps:=![⟨(895511761/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(895511761/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0461_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000002027/10000000000000:ℚ),(1097537/100000000:ℚ),(212203/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0461_3_valid : cap_relativeHlawka330Band1Box0461_3.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0461_3) (p:=(27/8:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(895511761/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0461_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9977866636381/10000000000000:ℚ),(1096849/100000000:ℚ),(247859/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0461_4_valid : cap_relativeHlawka330Band1Box0461_4.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0461_4) (p:=(27/8:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4645340293/500000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(4645340293/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0461_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9955762673881/10000000000000:ℚ),(1981629/100000000:ℚ),(1981629/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0461_6_valid : cap_relativeHlawka330Band1Box0461_6.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0461_6) (p:=(27/8:ℚ)) (caps:=![⟨(895511761/1000000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(4645340293/500000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(4645340293/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0461 : ChartReplay 64 139 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative541d160n64 (by decide) (541/381:ℚ) 9155052392492255238774651634029490526998598811176541032853907926045827076919054412961535839711949274849316160492449135058903850538941544606661670744504920737553428370679926781590302555922084797663631655426652713979823840796695740012702771214009486854086221186471225746526906104727521640257991412553051303423600544541479127438831119743545764650716930337012151938402667554543492411950372424500103800230351116122688755504218523106485231318815088830158866278775144222030658806853324030727693251262684290330221365391175292816874192056621206565241106239827824994516761843568606718491995271496483160297121267074521424827753451713447273596988012397826249312047535542108676926901252683876812802306247404475571415140320568604750051398711249035369474859251946495975469338504123490897091207086057039058949523793643602777628870362761163584027372661725572370685789257785721120940539119649376491572115586089547728304183343386914026002971713299441235612463722454386258500012698645774253595205920897430934352715108947596566908979897355560018504718736105539712213747064726459013671591854537397595591197541174734217480852169353869615337727203995588605475609158075422687044098251714164073803619765952204443185315470707438586506807612350152600740210369814025169207963436712861175523461559348120393290320708759831981313719360854639806151224640281862981098098870930593010248369087885311567802742162058791757990159941563759330000119613630431949211936230766921830866712966127239120804169546877312087015831590055276494513802156966456713095881998731194325174940721822706126857356849741934552993433361151868808260482599231969616019822279529699549665163798117125804617375719584695811742343010608225835419688267465400289280019077856701134070493676299635479779324671953286920966012595747277842175096639271016919235748880773300614754346581314288306032643737021295720606570607842353577130234020832137993562623695453261478525510392296929510806441458107009159731522487259104400566577277077992615746646500615427695305298367390866526768152958472837541682115257598168965745180722747013586614730688527256568288878838239391200320149483330563260802103845149468634594684573711466421702609273630129942069304697560948338760697179876733139427033260947323378232398162890065162000863193619188652433179544557325462104696848488875407957847308072266244058949183938315157881434300118726242432684497418815183583462210838156142337764705191922175800597088341842739546423612731473465009344569444242591612089854434488947562392598154032314516087515487455966686098526983551046292575354266718369556822985323896158972025602445787468463814662942831651862095164368725307223721399103542596276855933694162016163492390182911162313425858172435758048833275783043395366904472865059487675461752007999559848129327728545790551147436225722033000927021906217680837951914815030703892140442617078029766850733748229304975513628159012575749894502803095658114397942590253523507343416277804252962119771375765321906376186211205419116729806191451840673128213576455787540912501661537547919916470335863236702837328869745744253098853032272191228475644512068860266815844065796353395469472717329598873707155115289566406439469236070492286851894366087145868619768658659220647577333640372735603366215250377888734972097920280365561141649441316125937016871748453577919728302531563827822679067189743825426489921105916291654665495335054814186320218493082547817058193326970579279453150643710342139378330465425084783694209886268977812310675793707838394485489973512878934738475115546393964452090491788426523214835418451422120478015458168800063536729779582660806122651988922294769991411845961251 j.val
  caps := ![cap_relativeHlawka330Band1Box0460_6,cap_relativeHlawka330Band1Box0460_1,cap_relativeHlawka330Band1Box0461_2,cap_relativeHlawka330Band1Box0461_3,cap_relativeHlawka330Band1Box0461_4,cap_relativeHlawka330Band1Box0460_8,cap_relativeHlawka330Band1Box0461_6,cap_relativeHlawka330Band1Box0460_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0461_0 : ReplayLeaf 139 8 := (decodeReplayLeaf 16 3782995572678785294414912558211240978300960072992875343522350225396343156713172487757418033040718523299636176691110689620085368855897114653093056903650561535840394257366147905030527077583674446061161990259853204106255889611397705310709916822528129 (-437891587538938167923227/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0461_1 : ReplayLeaf 139 8 := (decodeReplayLeaf 16 3782947047245627255378376297292561458201505804681506130162080831492783877913849352353842172921993420911675027103158159749201816615897215964543581530345936720256491725349496799893852993721860183121460804926054416823553210874596595833281799889956993 (-13683936559288468159559/3140625000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0461_2 : ReplayLeaf 139 8 := (decodeReplayLeaf 16 3783191758165927912175723581252598792539995036108927346418977991505825039273723641126862592708876923153646368181847365621361971948240822859434651883457088902267577096414829616077469714722489939176674468876676953503847107131058310147956145211203713 (-87582859157179250575823/20100000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0461_3 : ReplayLeaf 139 8 := (decodeReplayLeaf 16 3783139768490896697712633780401230754284902511575077053853921965548764533065829828863079144238288940926237560310373707744642154448803072233245215266878307640907550751157229766280049335319700285327563708109379115874178849016281032189711732889325697 (-437908278143543872303801/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0461_4 : ReplayLeaf 139 8 := (decodeReplayLeaf 16 3771393540128751375536991874649437332334776196554881989345505490023046389235729504134561796204446864960133572602593477467309052538192067968940421725395416325193315332688053076495806430505232402745643099270690283488757650530282826868299030465155201 (-436548627791052364729981/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0461_5 : ReplayLeaf 139 8 := (decodeReplayLeaf 16 3782990545621029181670575291267472126182115316802564021456582953430761111034415148346936463370140281809370503832577270909029058910694797361472148424060925304887262735320378536449666489857884238308283590640002178744423554991663140325245855791947905 (-87578201908085382075287/20100000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0461_6 : ReplayLeaf 139 8 := (decodeReplayLeaf 16 3782435251090972951579491668830025585932380037540358870358796896176815230781175910508333690601838797302629500516516165990837683264726002375809947431484503590811439320594626774551458580938812530272582424701008273365248301319738539317305652572270850 (-437826727427315492221489/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0461_7 : ReplayLeaf 139 8 := (decodeReplayLeaf 16 3781993495134794816543787769093634912945733570754246901677396997492664124424523191172016705218654750490873440237890398945460770364173830164047871739509695060337441998150885092394430071351802560005438611742310772318701652171322337764408095566934274 (-17511023533136479131847/4020000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0461_8 : ReplayLeaf 139 8 := (decodeReplayLeaf 16 3782939441541665409903163633015121515619301218054403725768965671880262354113726879403646879695940892648909784810693539270043094666451932036651714536825776308652530023767906647091129958124182772793236511692289500834064878369966255876518087107227906 (-17515403720046187095847/4020000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0461_9 : ReplayLeaf 139 8 := (decodeReplayLeaf 16 3782570981650385810156918821704469347946039499616866210246763203704267388586433632793678303625879237522648472450661600261377496392618849082585487995650985519493120156725068626391377397748434344741494577273687856071915983455377252938503502576431362 (-437842436155048386220861/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0461_10 : ReplayLeaf 139 8 := (decodeReplayLeaf 16 3781914390604197858350710877590211847789721507809752480985526924158760209140550004523939345489262154790955617519957518674948301376167895521346109165377957404400684333339678394910157104764932063657340513932131015073638600708550253175253708202111106 (-437766447662524282448683/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0461_11 : ReplayLeaf 139 8 := (decodeReplayLeaf 16 3781892224665595257278935588618585759906617481378717114564859205719752431476888993838109666303049909451975978834677463344327565052505214535381253753056267069885190036031383919823412353707825564667668421221136068392511738065308340008754012413702406 (-437763868091245966123369/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0461_12 : ReplayLeaf 139 8 := (decodeReplayLeaf 16 3782396988148777387123917904656656455302652470472011363252386321305372797670656368816140907970957064925202674292062788721900000410643741652379007245198431948185430555107697346235245101858996604222650268608892547726009068714997879006607858937938050 (-437822312405045512123369/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0461_13 : ReplayLeaf 139 8 := (decodeReplayLeaf 16 3782357813563984540024254841562151528904801863110637114948193323419453932051313628926023028341577129479375402965587767612492865270920018476695084139916394967272094836575749973216295300141967082047811163499576188378732906105636629220968982753259782 (-87563551613415591819611/20100000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0461_14 : ReplayLeaf 139 8 := (decodeReplayLeaf 16 3782022224900104756400462035633221378004836272547307792089501157037836828114443671666838145662565709298900372792375383805260401370582309676342145568739867409209178869737588437804157299362682751352876631439986628827918339839399718924458579585347847 (-218889460953903193529981/50250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0461_15 : ReplayLeaf 139 8 := (decodeReplayLeaf 16 3782433714322021212187038981768715510603824248206798753280148911670408534576696540876331360605070629431125877371164910664538196951913154002085148654644680916863696705433094150992741040527883712505297056060072708328469641439375171204832847732355330 (-218913272218758254881757/50250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0461_16 : ReplayLeaf 139 8 := (decodeReplayLeaf 16 3782313117029739125975603897411004496094752472336479435214133856604263505683861360907916097875278171805021852785564751445452092156530528236364913022474762326205287456860806396595490461761196760977691987710733875976931325681255418003875066847637766 (-437812601454394781720689/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0461_17 : ReplayLeaf 139 8 := (decodeReplayLeaf 16 3781383606236568054009511257487216718800593022414567529169859062551760156090802219524337109745259168165050709034687128519154150220596683519498016910549002748220062019236771624826033238763954569670223386797921411041069921896304223873850328154059015 (-218852499806897145854981/50250000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0461 : ChartTree 139 8 :=
  .split 0 false
    (.split 1 true
      (.split 2 true
        (.split 1 false
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band1Box0461_0)
            (.leaf leaf_relativeHlawka330Band1Box0461_1))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band1Box0461_2)
            (.leaf leaf_relativeHlawka330Band1Box0461_3)))
        (.leaf leaf_relativeHlawka330Band1Box0461_4))
      (.leaf leaf_relativeHlawka330Band1Box0461_5))
    (.split 1 true
      (.split 2 true
        (.split 0 true
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band1Box0461_6)
              (.leaf leaf_relativeHlawka330Band1Box0461_7))
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band1Box0461_8)
              (.leaf leaf_relativeHlawka330Band1Box0461_9)))
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band1Box0461_10)
              (.leaf leaf_relativeHlawka330Band1Box0461_11))
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band1Box0461_12)
              (.leaf leaf_relativeHlawka330Band1Box0461_13))))
        (.leaf leaf_relativeHlawka330Band1Box0461_14))
      (.split 2 true
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band1Box0461_15)
          (.leaf leaf_relativeHlawka330Band1Box0461_16))
        (.leaf leaf_relativeHlawka330Band1Box0461_17)))

private def supportIndex_relativeHlawka330Band1Box0461 {n : ℕ} (start : ℕ) (h : start+n≤139)
    (j : Fin n) : Fin 139 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0461_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0461.support (supportIndex_relativeHlawka330Band1Box0461 0 (by decide) j)).witness).Valid supportGridRelative541d160n64 (541/381:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0461_through128 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0461.support (supportIndex_relativeHlawka330Band1Box0461 64 (by decide) j)).witness).Valid supportGridRelative541d160n64 (541/381:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0461_through139 : ∀ j : Fin 11, ((model_relativeHlawka330Band1Box0461.support (supportIndex_relativeHlawka330Band1Box0461 128 (by decide) j)).witness).Valid supportGridRelative541d160n64 (541/381:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0461 : ∀ j, ((model_relativeHlawka330Band1Box0461.support j).witness).Valid supportGridRelative541d160n64 (541/381:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0461 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0461_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0461 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0461_through128 a
    rwa [hEq] at hValid
  by_cases ht139 : j.val<139
  · let a : Fin 11 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0461 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0461_through139 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0461_0_valid : leaf_relativeHlawka330Band1Box0461_0.Valid model_relativeHlawka330Band1Box0461 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0461) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band1Box0461_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0461_1_valid : leaf_relativeHlawka330Band1Box0461_1.Valid model_relativeHlawka330Band1Box0461 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0461) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0461_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0461_2_valid : leaf_relativeHlawka330Band1Box0461_2.Valid model_relativeHlawka330Band1Box0461 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0461) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band1Box0461_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0461_3_valid : leaf_relativeHlawka330Band1Box0461_3.Valid model_relativeHlawka330Band1Box0461 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0461) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band1Box0461_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0461_4_valid : leaf_relativeHlawka330Band1Box0461_4.Valid model_relativeHlawka330Band1Box0461 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0461) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band1Box0461_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0461_5_valid : leaf_relativeHlawka330Band1Box0461_5.Valid model_relativeHlawka330Band1Box0461 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0461) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka330Band1Box0461_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0461_6_valid : leaf_relativeHlawka330Band1Box0461_6.Valid model_relativeHlawka330Band1Box0461 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0461) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band1Box0461_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0461_7_valid : leaf_relativeHlawka330Band1Box0461_7.Valid model_relativeHlawka330Band1Box0461 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0461) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0461_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0461_8_valid : leaf_relativeHlawka330Band1Box0461_8.Valid model_relativeHlawka330Band1Box0461 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0461) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band1Box0461_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0461_9_valid : leaf_relativeHlawka330Band1Box0461_9.Valid model_relativeHlawka330Band1Box0461 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0461) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band1Box0461_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0461_10_valid : leaf_relativeHlawka330Band1Box0461_10.Valid model_relativeHlawka330Band1Box0461 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0461) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band1Box0461_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0461_11_valid : leaf_relativeHlawka330Band1Box0461_11.Valid model_relativeHlawka330Band1Box0461 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0461) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0461_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0461_12_valid : leaf_relativeHlawka330Band1Box0461_12.Valid model_relativeHlawka330Band1Box0461 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0461) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band1Box0461_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0461_13_valid : leaf_relativeHlawka330Band1Box0461_13.Valid model_relativeHlawka330Band1Box0461 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0461) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band1Box0461_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0461_14_valid : leaf_relativeHlawka330Band1Box0461_14.Valid model_relativeHlawka330Band1Box0461 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0461) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band1Box0461_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0461_15_valid : leaf_relativeHlawka330Band1Box0461_15.Valid model_relativeHlawka330Band1Box0461 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0461) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false) leaf_relativeHlawka330Band1Box0461_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0461_16_valid : leaf_relativeHlawka330Band1Box0461_16.Valid model_relativeHlawka330Band1Box0461 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0461) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka330Band1Box0461_16 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0461_17_valid : leaf_relativeHlawka330Band1Box0461_17.Valid model_relativeHlawka330Band1Box0461 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0461) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka330Band1Box0461_17 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0461 : tree_relativeHlawka330Band1Box0461.Valid model_relativeHlawka330Band1Box0461 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0461_0_valid,leaf_relativeHlawka330Band1Box0461_1_valid⟩,⟨leaf_relativeHlawka330Band1Box0461_2_valid,leaf_relativeHlawka330Band1Box0461_3_valid⟩⟩,leaf_relativeHlawka330Band1Box0461_4_valid⟩,leaf_relativeHlawka330Band1Box0461_5_valid⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0461_6_valid,leaf_relativeHlawka330Band1Box0461_7_valid⟩,⟨leaf_relativeHlawka330Band1Box0461_8_valid,leaf_relativeHlawka330Band1Box0461_9_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band1Box0461_10_valid,leaf_relativeHlawka330Band1Box0461_11_valid⟩,⟨leaf_relativeHlawka330Band1Box0461_12_valid,leaf_relativeHlawka330Band1Box0461_13_valid⟩⟩⟩,leaf_relativeHlawka330Band1Box0461_14_valid⟩,⟨⟨leaf_relativeHlawka330Band1Box0461_15_valid,leaf_relativeHlawka330Band1Box0461_16_valid⟩,leaf_relativeHlawka330Band1Box0461_17_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0461 (p : ℝ) (hpa : (27/8 : ℝ)≤p) (hpb : p≤(541/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (13864681/11306250 : ℝ) (54502873/25125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0461.orders model_relativeHlawka330Band1Box0461.signs := by
    simpa only [model_relativeHlawka330Band1Box0461,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0461.orders model_relativeHlawka330Band1Box0461.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0461.orders model_relativeHlawka330Band1Box0461.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0461.caps j).Valid (27/8 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0460_6_valid
    · exact cap_relativeHlawka330Band1Box0460_1_valid
    · exact cap_relativeHlawka330Band1Box0461_2_valid
    · exact cap_relativeHlawka330Band1Box0461_3_valid
    · exact cap_relativeHlawka330Band1Box0461_4_valid
    · exact cap_relativeHlawka330Band1Box0460_8_valid
    · exact cap_relativeHlawka330Band1Box0461_6_valid
    · exact cap_relativeHlawka330Band1Box0460_7_valid
  have hExtra : model_relativeHlawka330Band1Box0461.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0461.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0461,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0461.signs i (model_relativeHlawka330Band1Box0461.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0461 p (27/8 : ℝ) (541/160:ℚ) (541/381:ℚ) supportGridRelative541d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative541d160n64,support_relativeHlawka330Band1Box0461,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0461 valid_relativeHlawka330Band1Box0461
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (27/8 : ℝ)≤p) (hb : p≤(541/160 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (13864681/11306250 : ℝ) (54502873/25125000 : ℝ) (720403/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band1Box0460 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band1Box0461 p ha hb X h he ht

#print axioms solution
