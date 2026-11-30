-- Prove2me | solution 1 for Hlawka330.b3r7
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T02:49:06.376681+00:00
-- url     : https://prove2.me/submissions/efd3e0e7-f841-4a0c-894a-faede864331d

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

def gridExponentsRelative277d80n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10220396657283, 10220396657286), (10442174609604, 10442174609607), (10665321387936, 10665321387939),
  (10889824820823, 10889824820826), (11115673022997, 11115673023000), (11342854384579, 11342854384582), (11571357560846, 11571357560849),
  (11801171462517, 11801171462520), (12032285246518, 12032285246521), (12264688307213, 12264688307216), (12498370268053, 12498370268056),
  (12733320973632, 12733320973635), (12969530482118, 12969530482121), (13206989058042, 13206989058045), (13445687165407, 13445687165410),
  (13685615461133, 13685615461136), (13926764788775, 13926764788778), (14169126172537, 14169126172540), (14412690811539, 14412690811542),
  (14657450074341, 14657450074344), (14903395493691, 14903395493694), (15150518761507, 15150518761510), (15398811724064, 15398811724067),
  (15648266377379, 15648266377382), (15898874862786, 15898874862789), (16150629462692, 16150629462695), (16403522596503, 16403522596506),
  (16657546816707, 16657546816710), (16912694805113, 16912694805116), (17168959369238, 17168959369241), (17426333438832, 17426333438835),
  (17684810062527, 17684810062530), (17944382404623, 17944382404626), (18205043741985, 18205043741988), (18466787461062, 18466787461065),
  (18729607055002, 18729607055005), (18993496120886, 18993496120889), (19258448357048, 19258448357051), (19524457560498, 19524457560501),
  (19791517624431, 19791517624434), (20059622535821, 20059622535824), (20328766373102, 20328766373105), (20598943303927, 20598943303930),
  (20870147582996, 20870147582999), (21142373549965, 21142373549968), (21415615627421, 21415615627424), (21689868318919, 21689868318922),
  (21965126207089, 21965126207092), (22241383951802, 22241383951805), (22518636288390, 22518636288393), (22796878025929, 22796878025932),
  (23076104045573, 23076104045576), (23356309298937, 23356309298940), (23637488806532, 23637488806535), (23919637656251, 23919637656254),
  (24202751001895, 24202751001898), (24486824061745, 24486824061748), (24771852117180, 24771852117183), (25057830511332, 25057830511335),
  (25344754647782, 25344754647785), (25632619989291, 25632619989294), (25921422056572, 25921422056575), (26211156427097, 26211156427100),
  (26501818733930, 26501818733933)
]

def supportGridRelative277d80n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative277d80n64[i.val]!⟩

theorem supportGridValidRelative277d80n64 : supportGridRelative277d80n64.Valid (277/197:ℚ) (277/197:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (69/20 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (222517462171/1000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (381153453621/2500000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (1222517462171/1000000000000 : ℝ) ^ (69/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1222517462171/1000000000000:ℚ)) (y:=(2:ℚ)) (p:=(69/20:ℚ)) ⟨1222517462171, 1000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6874894218097/5000000000000 : ℝ) ^ (69/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6874894218097/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(69/20:ℚ)) ⟨6874894218097, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (69/20 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(125451/100000:ℚ),(529257/250000:ℚ),(727283/1000000:ℚ),(222517462171/1000000000000:ℚ),(381153453621/2500000000000:ℚ)⟩
private def cap_relativeHlawka330Band3Box0070_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000001163/5000000000000:ℚ),(8881/5000000:ℚ),(8881/5000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0070_0_valid : cap_relativeHlawka330Band3Box0070_0.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0070_0) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0070_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000001163/5000000000000:ℚ),(8881/5000000:ℚ),(967937/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0070_1_valid : cap_relativeHlawka330Band3Box0070_1.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0070_1) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0070_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4990121045981/5000000000000:ℚ),(1758253/100000000:ℚ),(44381/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0070_2_valid : cap_relativeHlawka330Band3Box0070_2.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0070_2) (p:=(69/20:ℚ)) (caps:=![⟨(3830977041/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0070_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000001163/5000000000000:ℚ),(967937/100000000:ℚ),(8881/5000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0070_3_valid : cap_relativeHlawka330Band3Box0070_3.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0070_3) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0070_4 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4990121045981/5000000000000:ℚ),(44381/25000000:ℚ),(1758253/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0070_4_valid : cap_relativeHlawka330Band3Box0070_4.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0070_4) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0070_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4990121045981/5000000000000:ℚ),(1758253/100000000:ℚ),(967413/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0070_5_valid : cap_relativeHlawka330Band3Box0070_5.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0070_5) (p:=(69/20:ℚ)) (caps:=![⟨(3830977041/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0070_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4990121045981/5000000000000:ℚ),(967413/100000000:ℚ),(1758253/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0070_6_valid : cap_relativeHlawka330Band3Box0070_6.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0070_6) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0070_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(967937/100000000:ℚ),(967937/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0070_7_valid : cap_relativeHlawka330Band3Box0070_7.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0070_7) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0070_8 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9960506778503/10000000000000:ℚ),(1757301/100000000:ℚ),(1757301/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0070_8_valid : cap_relativeHlawka330Band3Box0070_8.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0070_8) (p:=(69/20:ℚ)) (caps:=![⟨(3830977041/5000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0070 : ChartReplay 64 65 9 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative277d80n64 (by decide) (277/197:ℚ) 322162552230167242839948828450094524165696810391849212328858094060335169743790591142706429041018425273238092890927450508710716581913277800791922294646603370725774852393941372211562261957746215913772729144442414180148607371936170057895668853341864729736407156270795879188244290399007662341272434736308809793149372227824370889637495329397863159132170689607643942984146473342059257258200298919785406320784556872146400744343145480794675885905147802514036630707158444681239636013641709531969907290131459888073464220120500573044435779771958438888599552391624245052260784911099856895831976547629965311283132673765938605165453088654940312441710261693156420264787108385691220275255020377462932932460919169097416754787180826054662154762257383607960586250039201877557722698574455572073293409838713101842684121383072081983541461076313884297642378354058503447410246045194822666185719252434957252266412793340063275644111532724473305658059418996876304120974906338377981618415598596825534206020608471494879761979502042757068659654221008370894457034574973925616903784550417328490751702714340302964686393996098938659260979067259807510986846766441301547983904132539406793333314646836369209589775823627111596857577384509764170634815040976364773519743839778980296082820219333125522144057562249877105860188597765226972953970146543787969134911551440615047767149767874216741299893567519575584670024268810829528003362760504624148003770982368376104412374434091269460068751920793910983416961301835423555038792460535159545051725573600770898529603710232964636600965995307032264474829783002946070891278138586546543837675723479554246912872413678291253400623571166018550321330156243573213046650345596381024649442023 j.val
  caps := ![cap_relativeHlawka330Band3Box0070_0,cap_relativeHlawka330Band3Box0070_1,cap_relativeHlawka330Band3Box0070_2,cap_relativeHlawka330Band3Box0070_3,cap_relativeHlawka330Band3Box0070_4,cap_relativeHlawka330Band3Box0070_5,cap_relativeHlawka330Band3Box0070_6,cap_relativeHlawka330Band3Box0070_7,cap_relativeHlawka330Band3Box0070_8]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0070_0 : ReplayLeaf 65 9 := (decodeReplayLeaf 16 3929362969552695654542028641684473771417663475206410346029564727182320138982495844461299871699177347087683026589008323779923111554761948976184252923354950689712100854926216494603206188730709478314772333599680483664941557945096066019733010998329600 (-1131427825938346289/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0070_1 : ReplayLeaf 65 9 := (decodeReplayLeaf 16 3928947026105513698468523582663647186262797164080209608387187305243631521395911323473683241681362749256449445462598517304033858802251083228375042824998199537822875764528834589504347687296910159919276800358162426142568730888954945498444447753146496 (-1131308058730877607/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0070_2 : ReplayLeaf 65 9 := (decodeReplayLeaf 16 3928511938163768219149349922425545274321347197107408322617122824120993591240876198061457612099495164009845232837231523628482829443095263129628276080060016201004384263599587571614249723333731181366337823891723975488426711817633143472209474987458819 (-141397846161313971/31250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0070_3 : ReplayLeaf 65 9 := (decodeReplayLeaf 16 3930210380418162018471895158422319248379131068395326338326446653697030049149036891245298644946770173237339017158616921227568447435091420255145189621771677522640557744661965065334005689611102949320971665130259337550869638500945843538615926019555587 (-565835916303895457/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0070_4 : ReplayLeaf 65 9 := (decodeReplayLeaf 16 3921261879002305076274206290916606204385698342846787468293633676327173843886974714463518186986502024807140420647209976055579989850824849810218425971252857413705262386229368262601647267463499626961631695708228681296982297842662732539425635621134466 (-2258190361925743939/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0070_5 : ReplayLeaf 65 9 := (decodeReplayLeaf 16 3930471657186818272748244941520823582792731073413461694809287394372548802973951746448300782061021147468714534686735942639562422717441531985960893522740655054413244101708986433818335887808126297547798239382013352142055740544632918984704314190037251 (-1131747060045622629/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0070_6 : ReplayLeaf 65 9 := (decodeReplayLeaf 16 3930238927854952091293015078848602513187330133581470006221010140574224551875345937498523079743573421806424540340926033652576069389733333580880131450993201351485407055334227804723640745276292770864307390866591530913205149315982894202200573682352387 (-905344034417961/200000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0070_7 : ReplayLeaf 65 9 := (decodeReplayLeaf 16 3929001021394261064157191122354582731109265441224850184925190659684275583569807930842392013047869639573777540724047446951588897792385368996755363244835729591697218347920441290330952805956829477830468518935604424830678406917201573184619972515561731 (-45252944538867753/10000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0070_8 : ReplayLeaf 65 9 := (decodeReplayLeaf 16 3929284203632207135347440584457513003718457443370989125795846851800182093152667789208891101161420910979146865280026828296425154709665881671835205405897485317608004643014324875827673587226224617505344281290608965901811207362117103567324775053230339 (-22628102979918951/5000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0070_9 : ReplayLeaf 65 9 := (decodeReplayLeaf 16 3929218591412064596778063353960519200737530176434185619069767335569552902705104710179535013116562000795863681964944511715962062304957480823125831339353960004564441911391085245929465437273664421914051194236636917062432832275827849598746982716768512 (-565693124039340307/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0070_10 : ReplayLeaf 65 9 := (decodeReplayLeaf 16 3929036861971837491858368753496859462893486081638306856142108756452176317676280228524549031259934197402999530462195709074462301726018688993779832145930862512233191648986916083653314008853656752004789039623533361753216674189211517149385857786937602 (-2262667822576412491/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0070_11 : ReplayLeaf 65 9 := (decodeReplayLeaf 16 3928176115077505539241386349584588234356895315920737508860661802693629490306419614969654380406990806225531781970012103928074810008899718594605767054088694448926569257591997837036587572547274552721667908996403781762342028225780536039419094002323586 (-2262172164162624567/500000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0070 : ChartTree 65 9 :=
  .split 2 false
    (.split 0 true
      (.split 1 false
        (.split 1 true
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band3Box0070_0)
            (.leaf leaf_relativeHlawka330Band3Box0070_1))
          (.leaf leaf_relativeHlawka330Band3Box0070_2))
        (.leaf leaf_relativeHlawka330Band3Box0070_3))
      (.leaf leaf_relativeHlawka330Band3Box0070_4))
    (.split 0 true
      (.split 1 false
        (.split 2 true
          (.leaf leaf_relativeHlawka330Band3Box0070_5)
          (.split 1 true
            (.leaf leaf_relativeHlawka330Band3Box0070_6)
            (.leaf leaf_relativeHlawka330Band3Box0070_7)))
        (.split 2 true
          (.leaf leaf_relativeHlawka330Band3Box0070_8)
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band3Box0070_9)
            (.leaf leaf_relativeHlawka330Band3Box0070_10))))
      (.leaf leaf_relativeHlawka330Band3Box0070_11))

private def supportIndex_relativeHlawka330Band3Box0070 {n : ℕ} (start : ℕ) (h : start+n≤65)
    (j : Fin n) : Fin 65 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0070_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0070.support (supportIndex_relativeHlawka330Band3Box0070 0 (by decide) j)).witness).Valid supportGridRelative277d80n64 (277/197:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0070_through65 : ∀ j : Fin 1, ((model_relativeHlawka330Band3Box0070.support (supportIndex_relativeHlawka330Band3Box0070 64 (by decide) j)).witness).Valid supportGridRelative277d80n64 (277/197:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0070 : ∀ j, ((model_relativeHlawka330Band3Box0070.support j).witness).Valid supportGridRelative277d80n64 (277/197:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0070 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0070_through64 a
    rwa [hEq] at hValid
  by_cases ht65 : j.val<65
  · let a : Fin 1 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0070 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0070_through65 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0070_0_valid : leaf_relativeHlawka330Band3Box0070_0.Valid model_relativeHlawka330Band3Box0070 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0070) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka330Band3Box0070_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0070_1_valid : leaf_relativeHlawka330Band3Box0070_1.Valid model_relativeHlawka330Band3Box0070 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0070) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka330Band3Box0070_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0070_2_valid : leaf_relativeHlawka330Band3Box0070_2.Valid model_relativeHlawka330Band3Box0070 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0070) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 1 true true) leaf_relativeHlawka330Band3Box0070_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0070_3_valid : leaf_relativeHlawka330Band3Box0070_3.Valid model_relativeHlawka330Band3Box0070 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0070) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band3Box0070_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0070_4_valid : leaf_relativeHlawka330Band3Box0070_4.Valid model_relativeHlawka330Band3Box0070 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0070) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band3Box0070_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0070_5_valid : leaf_relativeHlawka330Band3Box0070_5.Valid model_relativeHlawka330Band3Box0070 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0070) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 2 true false) leaf_relativeHlawka330Band3Box0070_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0070_6_valid : leaf_relativeHlawka330Band3Box0070_6.Valid model_relativeHlawka330Band3Box0070 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0070) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 1 true false) leaf_relativeHlawka330Band3Box0070_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0070_7_valid : leaf_relativeHlawka330Band3Box0070_7.Valid model_relativeHlawka330Band3Box0070 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0070) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 1 true true) leaf_relativeHlawka330Band3Box0070_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0070_8_valid : leaf_relativeHlawka330Band3Box0070_8.Valid model_relativeHlawka330Band3Box0070 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0070) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 2 true false) leaf_relativeHlawka330Band3Box0070_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0070_9_valid : leaf_relativeHlawka330Band3Box0070_9.Valid model_relativeHlawka330Band3Box0070 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0070) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 2 true true).bisect 0 false false) leaf_relativeHlawka330Band3Box0070_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0070_10_valid : leaf_relativeHlawka330Band3Box0070_10.Valid model_relativeHlawka330Band3Box0070 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 2 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0070) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 2 true true).bisect 0 false true) leaf_relativeHlawka330Band3Box0070_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0070_11_valid : leaf_relativeHlawka330Band3Box0070_11.Valid model_relativeHlawka330Band3Box0070 (((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0070) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka330Band3Box0070_11 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0070 : tree_relativeHlawka330Band3Box0070.Valid model_relativeHlawka330Band3Box0070 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0070_0_valid,leaf_relativeHlawka330Band3Box0070_1_valid⟩,leaf_relativeHlawka330Band3Box0070_2_valid⟩,leaf_relativeHlawka330Band3Box0070_3_valid⟩,leaf_relativeHlawka330Band3Box0070_4_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band3Box0070_5_valid,⟨leaf_relativeHlawka330Band3Box0070_6_valid,leaf_relativeHlawka330Band3Box0070_7_valid⟩⟩,⟨leaf_relativeHlawka330Band3Box0070_8_valid,⟨leaf_relativeHlawka330Band3Box0070_9_valid,leaf_relativeHlawka330Band3Box0070_10_valid⟩⟩⟩,leaf_relativeHlawka330Band3Box0070_11_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0070 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(277/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0070.orders model_relativeHlawka330Band3Box0070.signs := by
    simpa only [model_relativeHlawka330Band3Box0070,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0070.orders model_relativeHlawka330Band3Box0070.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0070.orders model_relativeHlawka330Band3Box0070.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0070.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0070_0_valid
    · exact cap_relativeHlawka330Band3Box0070_1_valid
    · exact cap_relativeHlawka330Band3Box0070_2_valid
    · exact cap_relativeHlawka330Band3Box0070_3_valid
    · exact cap_relativeHlawka330Band3Box0070_4_valid
    · exact cap_relativeHlawka330Band3Box0070_5_valid
    · exact cap_relativeHlawka330Band3Box0070_6_valid
    · exact cap_relativeHlawka330Band3Box0070_7_valid
    · exact cap_relativeHlawka330Band3Box0070_8_valid
  have hExtra : model_relativeHlawka330Band3Box0070.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0070.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0070,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0070.signs i (model_relativeHlawka330Band3Box0070.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0070 p (69/20 : ℝ) (277/80:ℚ) (277/197:ℚ) supportGridRelative277d80n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative277d80n64,support_relativeHlawka330Band3Box0070,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0070 valid_relativeHlawka330Band3Box0070
private def cap_relativeHlawka330Band3Box0071_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(4990121045981/5000000000000:ℚ),(1758253/100000000:ℚ),(32497/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0071_5_valid : cap_relativeHlawka330Band3Box0071_5.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0071_5) (p:=(69/20:ℚ)) (caps:=![⟨(3830977041/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(175277459/2500000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(175277459/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0071_6 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(156044952551/156250000000:ℚ),(270609/25000000:ℚ),(322551/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0071_6_valid : cap_relativeHlawka330Band3Box0071_6.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0071_6) (p:=(69/20:ℚ)) (caps:=![⟨(3830977041/5000000000000:ℚ),(175277459/2500000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(31035188579/10000000000000:ℚ),(175277459/2500000000000:ℚ)⟩,⟨(31035188579/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0071_7 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(2490385106541/2500000000000:ℚ),(304237/12500000:ℚ),(322017/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0071_7_valid : cap_relativeHlawka330Band3Box0071_7.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0071_7) (p:=(69/20:ℚ)) (caps:=![⟨(31035188579/10000000000000:ℚ),(175277459/2500000000000:ℚ)⟩,⟨(31035188579/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(175277459/2500000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0071 : ChartReplay 64 134 11 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative277d80n64 (by decide) (277/197:ℚ) 6324191514951117534674651875334492552305434628338579020799007402743275594635541334709489001422823970986952911902654662779370400544575177069774172172137132203712901068706483183852299331168931403908237894983423618781842470324364901612114509895134441695738708859674005707909632374894190468963388445722994626837604111534009790324170624098810549663101264630221830465060911242466269183836303340231814596225914420817095282814463167883165578489251226809063566913174429743174497774744811093106832274833174121172021082546218624164466793880569270491634742502665299920506306766041981041076148589156768754234225873034524356195217985880438202757244130558410643435845829315317174444252775907502959617618257098970783179285158925391950906485556164949738376952743301952805771005284360531144046575906117089885631461682540458569962402567564287202629766299356065409765964318388550936640232378451325352894232676816902476840283825925590713451055084510519501157479205023393055502573616716809110701592859666647003780141499555869244159491505669877122833614916348284116040409343954739858499089920028098950097304721693459664452019325024511327337172894797394398795279268350175087463981623407632743590828238824072412423221661847566638641937299212293566914892938269783373189934878721386230042397622587090608716519357542548302151263025123051651054409423835094748233101218947734618226755786977274636826274315784979086620741198605576130209094752700726909082357718601101827353588314616674217867129046611628059923466981968235833973556206652215265681301456271778034206026007255633265547163809059632376698729106462601759373578476319865375790878020665340334215244403964225364514044890893795867309713385032699290882122994106712276692096837074543643840562896120382880867584647486216754932789870026002954309506690335169231503907723630897045234819885539975543065151404618970213373077772010894313029959916567150033529362782556936783332400732694547042239838400586001612501685024807320127584607864185418646419864650139895913100671461217869669064251117018617184700962166185355115140237215793578444579519113587160528819037515651022166796018498168397429771911149340826429439486160927114736391846244339690956442683679964497654640721488021892632131918335035248645125156566404713012017649786420892324692774987225267171012227086017319092024726277212567733023051168036871574067712347408427554828525183165786200124489593914424493489662729437827917084303153645646812701131302926138757027643738447710812232018052963084945051664673719024772246294589737277669731090758457589747849256321553575990851133381700006165065082895412964533437428799788758289229900169074999058554966356801193991504044588549401224445762550171235174677267855941223505970506516194813744481224016484520157387439485466248053463133167178033464494235924950363187139283489324256898326930638241658920350853929257613873151953816830149760137517090329792455323146874432332163662077434758621191542913158014543019909402136169118078153254066868029262882169295389749881440356797093070450051000220583698958536580366611398617422722439377286092322458031801559898636087817308607508829693609710585358894188886930678987022099223187958270286072510079018374078093519133233230318060862861079956441992031706076278069610381615071885428664692885488316270349695099378860588644300664359611998976238910168328597740415833654881354314708839215683427300335994885697191308747954784830323017978759456356895849911267070730793284353088862798285964066394659134154900581549158077156044755099356 j.val
  caps := ![cap_relativeHlawka330Band3Box0070_0,cap_relativeHlawka330Band3Box0070_1,cap_relativeHlawka330Band3Box0070_2,cap_relativeHlawka330Band3Box0070_3,cap_relativeHlawka330Band3Box0070_6,cap_relativeHlawka330Band3Box0071_5,cap_relativeHlawka330Band3Box0071_6,cap_relativeHlawka330Band3Box0071_7,cap_relativeHlawka330Band3Box0070_8,cap_relativeHlawka330Band3Box0070_5,cap_relativeHlawka330Band3Box0070_4]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0071_0 : ReplayLeaf 134 11 := (decodeReplayLeaf 16 3929660477602900399296577323824535776660586248732535945529538655678236656003897130274289812886616974363752027543847150757550882762937358617358065560363195007074413855195089905117734911933393813493311797438223714411370102790486530320357627779842304 (-1131513480629439353/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0071_1 : ReplayLeaf 134 11 := (decodeReplayLeaf 16 3929010971322047574912557773320859321336608154009913713550849498008481827089003433335744294640068004727113546057217648937382316548925337946621210419789624455129530955521408601861885312338306860125538237522791884901002110069951746493392025029517440 (-282831614481179141/62500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0071_2 : ReplayLeaf 134 11 := (decodeReplayLeaf 16 3928318669932940189317248097985000834805563326084795289702171351735459562191912787321896534959298078917298662278377781162267612525645986653981978545342177654928541018977374709124001411816889560219191318334241956666811386790348077896461457936056579 (-282781782674404467/62500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0071_3 : ReplayLeaf 134 11 := (decodeReplayLeaf 16 3914950941951693025976763356314646281325978351306927339672941679354174326328964378592562863924705793087657361110963984167595111924428427229126473130615809201606011499857987273238857963250811908012958437321633219878662870788789396194995809669038210 (-1803644793565941/400000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0071_4 : ReplayLeaf 134 11 := (decodeReplayLeaf 16 3929990674551984362759862141413978034773078270970699128209323585467230081210053481375927234386568876248611892190029004968236659874044758625787753090627025249534357462932714050889595577259712354957578330996517151330789489193231032456403076409950467 (-141451069105041591/31250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0071_5 : ReplayLeaf 134 11 := (decodeReplayLeaf 16 3914804636338140345704208599282021420346218184024931572874987125752267265346481057705398952715922171195789954304704600733233164783469504830200677870869303146048310501712131571851805800627341308453723345361465264372346352931660529583137682299973762 (-281808967130195209/62500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0071_6 : ReplayLeaf 134 11 := (decodeReplayLeaf 16 3930139584858675311320745901274151789043995743744997545079048981912729397972569281660799677310329026644648230712478219304748326797836098997329785795602854192428752656994387720711051228086913580659571931581368209767125607458023708836247734661906688 (-282912860970379259/62500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0071_7 : ReplayLeaf 134 11 := (decodeReplayLeaf 16 3930263724533624418063154247481872442161200487116783971099574405108538842851133195928520108679209997545572837010054827178428399326840864294571173530996345030578108118069457540282649657776561151630111421597518788462531004965035959762539385218629888 (-113168717689578749/25000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0071_8 : ReplayLeaf 134 11 := (decodeReplayLeaf 16 3928537203687204678832615564461728810949459782983962462263743412984465892067843875231964312844418110373741483729775454930907108206507107525043386427248797472416651254136627744481857407270376384913583827627010838372370710676400125964604514472263936 (-226238012518992383/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0071_9 : ReplayLeaf 134 11 := (decodeReplayLeaf 16 3930042039100662833424405902129260874404490434765849502579501628213137881128064925864984249597633141252806429168437692346664490559195630297648952953083344124850112375675351989915427771676247940122071424800393064776069926198106415099464296359231744 (-565811677304122693/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0071_10 : ReplayLeaf 134 11 := (decodeReplayLeaf 16 3929378467476865781642441900986079702694011745625006756611906016639296087238464877067190838296153539725387700147551961046674218339769450571777767848445293126545879464307678449013766918812439305697396321568385918832958445402435604735147670993756288 (-1131432277393521289/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0071_11 : ReplayLeaf 134 11 := (decodeReplayLeaf 16 3928717135889167142530274955135946626179984852574219286306004467934154794578821813140294574458369971623014653521186374069596128769119529982699766838825536878605019292950800603358560899443172231332036032409332328736946981646424942135450273791598720 (-1131241871257371429/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0071_12 : ReplayLeaf 134 11 := (decodeReplayLeaf 16 3930010418125969438764856305724487821726570470335792144750600239868037058940253496571645315713374784127042720393970656702027419181303202759912920776048255729425278777850434064296988637440685122998755814977568737489088975108769194660697677566542080 (-2263228509931100513/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0071_13 : ReplayLeaf 134 11 := (decodeReplayLeaf 16 3929328587603275607351655404434449678330232260413031710276706180643706312965735046411561974824598191723127551046412661500021777446208718404135051105657103497449547586046180118514171785864930187045501727006416158958208142510916049855238921583034624 (-2262835826800709737/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0071_14 : ReplayLeaf 134 11 := (decodeReplayLeaf 16 3929268054534752213442029471413626738911816244869299930859178335635898048909605320493007857678748552239773712977481722687684424116796702036062819579876268224432098231517039578117265440462859854307934587446986142676060061226335685977736191619367040 (-565700249143938909/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0071_15 : ReplayLeaf 134 11 := (decodeReplayLeaf 16 3928625502784578282350348977854532501374576466191881452033051784937020877265226064621356803693795010419128891923944317780465009699878796758748020401318759250559598402621940299458912155462167819425348570448563360985469624537495357411641017252343936 (-452486187397480229/100000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0071_16 : ReplayLeaf 134 11 := (decodeReplayLeaf 16 3930335093125601290389323514517756507055802087863878864299177592382945359575024980931345333914137798829351430331555346855712552989930441249439226280281740156671710912863186289596465761353410093857727464152950898869560886348620549150625674347962498 (-282926933341488783/62500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0071_17 : ReplayLeaf 134 11 := (decodeReplayLeaf 16 3930041987006800214497929148200719236244374047061794248820706103504823849740375124397351333318033211998460844519109668481099262920046132521812708289855366518841386927072388484178887149717124795175689330102148692210983285756164243339179200839909632 (-282905830945021733/62500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0071_18 : ReplayLeaf 134 11 := (decodeReplayLeaf 16 3930041987006800214497911797458956932945799088804356076295631075820001664600173351218469473550577048523843662060376755585090678519325118432151991246424478933501983909673605544706401780124981622174981459324985543098271559161590210543073405904584960 (-2263246658336373873/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0071_19 : ReplayLeaf 134 11 := (decodeReplayLeaf 16 3930516666284240269409762604270290772150899132911815636575056953397168755451553082751469533700430926807734104464579021136927949990574533597041104880560210283431542123937808669765032354301369818858101588312393869709369050997476572563046901899952256 (-1131760010759777661/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0071_20 : ReplayLeaf 134 11 := (decodeReplayLeaf 16 3929328717837932667502779037347123564728369141150163910534575100828879625035995734497872194975700957619284976843253577265653065928639368058190342699666819781930918990991539914214258936812560246308508979123206486667676661076366697583703934530191616 (-1131417955286972993/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0071_21 : ReplayLeaf 134 11 := (decodeReplayLeaf 16 3929328639697138546768836485122608600767624601306552810793743259211527266353823956870543749851602500026492321534165375009212548006637902350713792492639593391795074336386034097846309421287028339868895612634863724944159201836421715931390090813604096 (-2262835921591165937/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0071_22 : ReplayLeaf 134 11 := (decodeReplayLeaf 16 3930419849840307130101306675308557020685395438575909918077470852622261464009202496456860316999170548785108711305267882004978886469494999512057003988215748310717396541027274476636343181063131313932364260783315895206639104853269367782233045969764480 (-2263464331774509927/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0071_23 : ReplayLeaf 134 11 := (decodeReplayLeaf 16 3930361452620156291591623688920478909920285819680268121942492572021026578161986960248644511715211631544795169552527374630874255922275911607037509914414323621186245036747106689185944295101958360276462704698594096445963770778353394252048498229497986 (-565857663994993107/125000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0071 : ChartTree 134 11 :=
  .split 2 false
    (.split 1 true
      (.split 0 true
        (.split 1 false
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band3Box0071_0)
            (.leaf leaf_relativeHlawka330Band3Box0071_1))
          (.leaf leaf_relativeHlawka330Band3Box0071_2))
        (.leaf leaf_relativeHlawka330Band3Box0071_3))
      (.split 0 true
        (.leaf leaf_relativeHlawka330Band3Box0071_4)
        (.leaf leaf_relativeHlawka330Band3Box0071_5)))
    (.split 1 true
      (.split 0 true
        (.split 2 true
          (.split 0 false
            (.split 1 false
              (.split 2 true
                (.leaf leaf_relativeHlawka330Band3Box0071_6)
                (.split 2 false
                  (.leaf leaf_relativeHlawka330Band3Box0071_7)
                  (.leaf leaf_relativeHlawka330Band3Box0071_8)))
              (.leaf leaf_relativeHlawka330Band3Box0071_9))
            (.split 1 false
              (.leaf leaf_relativeHlawka330Band3Box0071_10)
              (.leaf leaf_relativeHlawka330Band3Box0071_11)))
          (.split 0 false
            (.split 1 false
              (.leaf leaf_relativeHlawka330Band3Box0071_12)
              (.leaf leaf_relativeHlawka330Band3Box0071_13))
            (.split 1 false
              (.leaf leaf_relativeHlawka330Band3Box0071_14)
              (.leaf leaf_relativeHlawka330Band3Box0071_15))))
        (.leaf leaf_relativeHlawka330Band3Box0071_16))
      (.split 0 true
        (.split 2 true
          (.split 0 false
            (.split 1 false
              (.leaf leaf_relativeHlawka330Band3Box0071_17)
              (.leaf leaf_relativeHlawka330Band3Box0071_18))
            (.leaf leaf_relativeHlawka330Band3Box0071_19))
          (.split 0 false
            (.split 1 false
              (.leaf leaf_relativeHlawka330Band3Box0071_20)
              (.leaf leaf_relativeHlawka330Band3Box0071_21))
            (.leaf leaf_relativeHlawka330Band3Box0071_22)))
        (.leaf leaf_relativeHlawka330Band3Box0071_23)))

private def supportIndex_relativeHlawka330Band3Box0071 {n : ℕ} (start : ℕ) (h : start+n≤134)
    (j : Fin n) : Fin 134 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0071_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0071.support (supportIndex_relativeHlawka330Band3Box0071 0 (by decide) j)).witness).Valid supportGridRelative277d80n64 (277/197:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0071_through128 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0071.support (supportIndex_relativeHlawka330Band3Box0071 64 (by decide) j)).witness).Valid supportGridRelative277d80n64 (277/197:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0071_through134 : ∀ j : Fin 6, ((model_relativeHlawka330Band3Box0071.support (supportIndex_relativeHlawka330Band3Box0071 128 (by decide) j)).witness).Valid supportGridRelative277d80n64 (277/197:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0071 : ∀ j, ((model_relativeHlawka330Band3Box0071.support j).witness).Valid supportGridRelative277d80n64 (277/197:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0071 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0071_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0071 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0071_through128 a
    rwa [hEq] at hValid
  by_cases ht134 : j.val<134
  · let a : Fin 6 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0071 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0071_through134 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0071_0_valid : leaf_relativeHlawka330Band3Box0071_0.Valid model_relativeHlawka330Band3Box0071 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0071) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band3Box0071_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0071_1_valid : leaf_relativeHlawka330Band3Box0071_1.Valid model_relativeHlawka330Band3Box0071 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0071) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band3Box0071_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0071_2_valid : leaf_relativeHlawka330Band3Box0071_2.Valid model_relativeHlawka330Band3Box0071 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0071) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band3Box0071_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0071_3_valid : leaf_relativeHlawka330Band3Box0071_3.Valid model_relativeHlawka330Band3Box0071 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0071) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka330Band3Box0071_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0071_4_valid : leaf_relativeHlawka330Band3Box0071_4.Valid model_relativeHlawka330Band3Box0071 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0071) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true).bisect 0 true false) leaf_relativeHlawka330Band3Box0071_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0071_5_valid : leaf_relativeHlawka330Band3Box0071_5.Valid model_relativeHlawka330Band3Box0071 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0071) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka330Band3Box0071_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0071_6_valid : leaf_relativeHlawka330Band3Box0071_6.Valid model_relativeHlawka330Band3Box0071 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0071) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false) leaf_relativeHlawka330Band3Box0071_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0071_7_valid : leaf_relativeHlawka330Band3Box0071_7.Valid model_relativeHlawka330Band3Box0071 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0071) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 true true).bisect 2 false false) leaf_relativeHlawka330Band3Box0071_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0071_8_valid : leaf_relativeHlawka330Band3Box0071_8.Valid model_relativeHlawka330Band3Box0071 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0071) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 true true).bisect 2 false true) leaf_relativeHlawka330Band3Box0071_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0071_9_valid : leaf_relativeHlawka330Band3Box0071_9.Valid model_relativeHlawka330Band3Box0071 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0071) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true) leaf_relativeHlawka330Band3Box0071_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0071_10_valid : leaf_relativeHlawka330Band3Box0071_10.Valid model_relativeHlawka330Band3Box0071 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0071) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false) leaf_relativeHlawka330Band3Box0071_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0071_11_valid : leaf_relativeHlawka330Band3Box0071_11.Valid model_relativeHlawka330Band3Box0071 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0071) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true) leaf_relativeHlawka330Band3Box0071_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0071_12_valid : leaf_relativeHlawka330Band3Box0071_12.Valid model_relativeHlawka330Band3Box0071 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0071) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 0 false false).bisect 1 false false) leaf_relativeHlawka330Band3Box0071_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0071_13_valid : leaf_relativeHlawka330Band3Box0071_13.Valid model_relativeHlawka330Band3Box0071 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0071) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 0 false false).bisect 1 false true) leaf_relativeHlawka330Band3Box0071_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0071_14_valid : leaf_relativeHlawka330Band3Box0071_14.Valid model_relativeHlawka330Band3Box0071 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0071) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 0 false true).bisect 1 false false) leaf_relativeHlawka330Band3Box0071_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0071_15_valid : leaf_relativeHlawka330Band3Box0071_15.Valid model_relativeHlawka330Band3Box0071 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0071) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true) leaf_relativeHlawka330Band3Box0071_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0071_16_valid : leaf_relativeHlawka330Band3Box0071_16.Valid model_relativeHlawka330Band3Box0071 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0071) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka330Band3Box0071_16 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0071_17_valid : leaf_relativeHlawka330Band3Box0071_17.Valid model_relativeHlawka330Band3Box0071 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0071) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false) leaf_relativeHlawka330Band3Box0071_17 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0071_18_valid : leaf_relativeHlawka330Band3Box0071_18.Valid model_relativeHlawka330Band3Box0071 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0071) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true) leaf_relativeHlawka330Band3Box0071_18 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0071_19_valid : leaf_relativeHlawka330Band3Box0071_19.Valid model_relativeHlawka330Band3Box0071 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0071) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka330Band3Box0071_19 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0071_20_valid : leaf_relativeHlawka330Band3Box0071_20.Valid model_relativeHlawka330Band3Box0071 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0071) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true).bisect 0 false false).bisect 1 false false) leaf_relativeHlawka330Band3Box0071_20 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0071_21_valid : leaf_relativeHlawka330Band3Box0071_21.Valid model_relativeHlawka330Band3Box0071 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0071) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true).bisect 0 false false).bisect 1 false true) leaf_relativeHlawka330Band3Box0071_21 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0071_22_valid : leaf_relativeHlawka330Band3Box0071_22.Valid model_relativeHlawka330Band3Box0071 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0071) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true).bisect 0 false true) leaf_relativeHlawka330Band3Box0071_22 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0071_23_valid : leaf_relativeHlawka330Band3Box0071_23.Valid model_relativeHlawka330Band3Box0071 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0071) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka330Band3Box0071_23 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0071 : tree_relativeHlawka330Band3Box0071.Valid model_relativeHlawka330Band3Box0071 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0071_0_valid,leaf_relativeHlawka330Band3Box0071_1_valid⟩,leaf_relativeHlawka330Band3Box0071_2_valid⟩,leaf_relativeHlawka330Band3Box0071_3_valid⟩,⟨leaf_relativeHlawka330Band3Box0071_4_valid,leaf_relativeHlawka330Band3Box0071_5_valid⟩⟩,⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0071_6_valid,⟨leaf_relativeHlawka330Band3Box0071_7_valid,leaf_relativeHlawka330Band3Box0071_8_valid⟩⟩,leaf_relativeHlawka330Band3Box0071_9_valid⟩,⟨leaf_relativeHlawka330Band3Box0071_10_valid,leaf_relativeHlawka330Band3Box0071_11_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band3Box0071_12_valid,leaf_relativeHlawka330Band3Box0071_13_valid⟩,⟨leaf_relativeHlawka330Band3Box0071_14_valid,leaf_relativeHlawka330Band3Box0071_15_valid⟩⟩⟩,leaf_relativeHlawka330Band3Box0071_16_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0071_17_valid,leaf_relativeHlawka330Band3Box0071_18_valid⟩,leaf_relativeHlawka330Band3Box0071_19_valid⟩,⟨⟨leaf_relativeHlawka330Band3Box0071_20_valid,leaf_relativeHlawka330Band3Box0071_21_valid⟩,leaf_relativeHlawka330Band3Box0071_22_valid⟩⟩,leaf_relativeHlawka330Band3Box0071_23_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0071 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(277/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0071.orders model_relativeHlawka330Band3Box0071.signs := by
    simpa only [model_relativeHlawka330Band3Box0071,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0071.orders model_relativeHlawka330Band3Box0071.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0071.orders model_relativeHlawka330Band3Box0071.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0071.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0070_0_valid
    · exact cap_relativeHlawka330Band3Box0070_1_valid
    · exact cap_relativeHlawka330Band3Box0070_2_valid
    · exact cap_relativeHlawka330Band3Box0070_3_valid
    · exact cap_relativeHlawka330Band3Box0070_6_valid
    · exact cap_relativeHlawka330Band3Box0071_5_valid
    · exact cap_relativeHlawka330Band3Box0071_6_valid
    · exact cap_relativeHlawka330Band3Box0071_7_valid
    · exact cap_relativeHlawka330Band3Box0070_8_valid
    · exact cap_relativeHlawka330Band3Box0070_5_valid
    · exact cap_relativeHlawka330Band3Box0070_4_valid
  have hExtra : model_relativeHlawka330Band3Box0071.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0071.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0071,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0071.signs i (model_relativeHlawka330Band3Box0071.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0071 p (69/20 : ℝ) (277/80:ℚ) (277/197:ℚ) supportGridRelative277d80n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative277d80n64,support_relativeHlawka330Band3Box0071,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0071 valid_relativeHlawka330Band3Box0071
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (69/20 : ℝ)≤p) (hb : p≤(277/80 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,0,2],![2,0,1]],![![0,2,1],![1,0,2],![2,1,0]]]
    let E : Fin 2 → Prop := ![((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band3Box0070 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band3Box0071 p ha hb X h he ht

#print axioms solution
