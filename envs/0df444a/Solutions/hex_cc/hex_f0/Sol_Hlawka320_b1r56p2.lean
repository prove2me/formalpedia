-- Prove2me | solution 1 for Hlawka320.b1r56p2
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T16:23:59.990205+00:00
-- url     : https://prove2.me/submissions/90a2ffae-b788-40ec-b723-28f56f6eaaf9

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

def gridExponentsRelative521d160n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10226280651253, 10226280651256), (10454109554765, 10454109554768), (10683473604258, 10683473604261),
  (10914359999038, 10914359999041), (11146756232457, 11146756232460), (11380650080989, 11380650080992), (11616029593847, 11616029593850),
  (11852883083131, 11852883083134), (12091199114465, 12091199114468), (12330966498088, 12330966498091), (12572174280373, 12572174280376),
  (12814811735757, 12814811735760), (13058868359040, 13058868359043), (13304333858052, 13304333858055), (13551198146640, 13551198146643),
  (13799451337992, 13799451337995), (14049083738239, 14049083738242), (14300085840350, 14300085840353), (14552448318292, 14552448318295),
  (14806162021437, 14806162021440), (15061217969207, 15061217969210), (15317607345948, 15317607345951), (15575321496011, 15575321496014),
  (15834351919039, 15834351919042), (16094690265443, 16094690265446), (16356328332060, 16356328332063), (16619258057979, 16619258057982),
  (16883471520539, 16883471520542), (17148960931476, 17148960931479), (17415718633215, 17415718633218), (17683737095313, 17683737095316),
  (17953008911024, 17953008911027), (18223526793998, 18223526794001), (18495283575103, 18495283575106), (18768272199354, 18768272199357),
  (19042485722964, 19042485722967), (19317917310490, 19317917310493), (19594560232087, 19594560232090), (19872407860853, 19872407860856),
  (20151453670270, 20151453670273), (20431691231728, 20431691231731), (20713114212137, 20713114212140), (20995716371621, 20995716371624),
  (21279491561280, 21279491561283), (21564433721036, 21564433721039), (21850536877545, 21850536877548), (22137795142173, 22137795142176),
  (22426202709047, 22426202709050), (22715753853154, 22715753853157), (23006442928516, 23006442928519), (23298264366409, 23298264366412),
  (23591212673641, 23591212673644), (23885282430887, 23885282430890), (24180468291071, 24180468291074), (24476764977796, 24476764977799),
  (24774167283824, 24774167283827), (25072670069600, 25072670069603), (25372268261816, 25372268261819), (25672956852024, 25672956852027),
  (25974730895284, 25974730895287), (26277585508849, 26277585508852), (26581515870895, 26581515870898), (26886517219283, 26886517219286),
  (27192584850349, 27192584850352)
]

def supportGridRelative521d160n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative521d160n64[i.val]!⟩

theorem supportGridValidRelative521d160n64 : supportGridRelative521d160n64.Valid (521/361:ℚ) (521/361:ℚ) := by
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
private def cap_relativeHlawka320Band1BoxCap560020_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1250000000393/1250000000000:ℚ),(35719/12500000:ℚ),(35719/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560020_0_valid : cap_relativeHlawka320Band1BoxCap560020_0.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560020_0) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560020_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9973277506957/10000000000000:ℚ),(285523/100000000:ℚ),(9467/390625:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560020_1_valid : cap_relativeHlawka320Band1BoxCap560020_1.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560020_1) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560020_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9973277506957/10000000000000:ℚ),(9467/390625:ℚ),(285523/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560020_2_valid : cap_relativeHlawka320Band1BoxCap560020_2.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560020_2) (p:=(13/4:ℚ)) (caps:=![⟨(11613350733/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560020_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(35719/12500000:ℚ),(338663/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560020_3_valid : cap_relativeHlawka320Band1BoxCap560020_3.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560020_3) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560020_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(338663/25000000:ℚ),(35719/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560020_4_valid : cap_relativeHlawka320Band1BoxCap560020_4.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560020_4) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560020_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(155415633119/156250000000:ℚ),(2421617/100000000:ℚ),(2421617/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560020_5_valid : cap_relativeHlawka320Band1BoxCap560020_5.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560020_5) (p:=(13/4:ℚ)) (caps:=![⟨(11613350733/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560020_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(338663/25000000:ℚ),(338663/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560020_6_valid : cap_relativeHlawka320Band1BoxCap560020_6.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560020_6) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560020_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2493319376779/2500000000000:ℚ),(135357/10000000:ℚ),(9467/390625:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560020_7_valid : cap_relativeHlawka320Band1BoxCap560020_7.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560020_7) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560020_8 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2493319376779/2500000000000:ℚ),(9467/390625:ℚ),(135357/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560020_8_valid : cap_relativeHlawka320Band1BoxCap560020_8.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560020_8) (p:=(13/4:ℚ)) (caps:=![⟨(11613350733/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band1BoxCap560020 : ChartReplay 64 128 9 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative521d160n64 (by decide) (521/361:ℚ) 32364916151816600700318639885643514549929953768184103001608065405633190896088425182495949436380344806888264690898510507518349184428138430482563278053662793479106057725947350446050653413146527727255984872055605165010689327636095714465586170470770289499846711415341419622758799355584751857934953770463617785721460646970778861524363048361648353761627951930610376974806446091770561717213733052786468798954057305997954202672585070434640172449931229376144653993889340803581920224700688410525414350041866382779272577421121221254988454925427281221520998857680833774805427721794437391278001828098359379406956732785809269971976567604866345815911487720845933721490033757140989636028751093302086384027413803039299382280784072417973958903310933761883954082826371895479675371180762962017609776209819440235235181210800539200430960216871909019957676078922502432784386060868591924195849326207786629719477855240477803869842598884790437448877453315870461676120444981722414853975329431712683123375038467718717271205508358784715872928496474767796829221959205285276727984731686226308992026799802904403202295049952849091046120748296020075830106256081240673382061991927049795819884721759893033785609143183817358189848975141985715156644238920961468671364963022073607960533749162627918296130126648114485630471693014654225230993994899779730500667646451589285569340253679126556928159457226560612706229074398228765174247317993654541177537585303158651228482579347539146417093433824075424959404388950784502428884803915613709857801069124339812309502300515033768455584537234577399665421870645656696447100490219559023374168534250578237813826305924176541662840521222670793309048304765442728410549299004342235713025723837388889377650783388060445252832262184511804921982268338649238700375866980630248805617143653886028473057733718653462429257687132633422391068315493657655594644795432319169492450797654106821677698037383150767218648333688159684041395351839320033027054083852831960334247947249972848545028250600523906365967216498864561857271600290293294607022230189141328154848368895361117205006582057271717798960311389836000032681503814419286270602417117537903930282229108973821843034178814410670793089347770880188560218646396166053722018470704824954990875384351955888333600890293484488289062152540060777289588184799614050309145391276011118428244240947702208766449805436532161659781853478411039897091886384514054985146573183300946347757811442884954013607358367375289410748799729968355460254508737475533295685342043946747424385517500952506704822193468781088302911571301664917498889301582871711179042694973598414142182128631900329296588276041244373830685028495474763241678730729885032175302304274023138255114144238526894810106759130842061341703860645545124506669213887802144850144608253563284488360982150731926269290581649152197026285354693996608369766157824202018891465360695930727862628230359131248028741123829138525234114729335978670321475379712477168531459373788180961512259653805432760453015487503885888772528883936873566815843383129126800535525288666540296712348521590003085527289033719662856430756005208354897947732851327868055025934916314688099236903661395514075990368396653130101400885571481467580449041975931045931245898124619575997263449137462830439280181230830389145046521241725184507039332472662491593588540583444525633378245128254200605583 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560020_0,cap_relativeHlawka320Band1BoxCap560020_1,cap_relativeHlawka320Band1BoxCap560020_2,cap_relativeHlawka320Band1BoxCap560020_3,cap_relativeHlawka320Band1BoxCap560020_4,cap_relativeHlawka320Band1BoxCap560020_5,cap_relativeHlawka320Band1BoxCap560020_6,cap_relativeHlawka320Band1BoxCap560020_7,cap_relativeHlawka320Band1BoxCap560020_8]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560020_0 : ReplayLeaf 128 9 := (decodeReplayLeaf 16 3545677344536061431262377074671691097641054837578811597759721078579521393768714912101646980322974093028836897108423295986721823767772996544040630902654268388976472951762559657532624777613084950284219694347938326286903227021741099412536650316873984 (-2552371731062547/625000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560020_1 : ReplayLeaf 128 9 := (decodeReplayLeaf 16 3545545703344874617103893053362206014311028493104038107430547904110948060770539914865006601351092694816477951739120555174008994556065028369435796153279172459294010311098137546634415040499721970671322777185459294731330090369925003146000423769677953 (-510455388964942359/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560020_2 : ReplayLeaf 128 9 := (decodeReplayLeaf 16 3545695785763476966341780796713725103996114785374730829621455455745625685156754884441085727118675211308972191194144238395696790624739372219328571133444367805012014261295330525803118160375940213878780954222575382400393249915922952440633158852116736 (-2041908058707665721/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560020_3 : ReplayLeaf 128 9 := (decodeReplayLeaf 16 3545504236630120659879985274472012155853801850701673259264374985249831566414610298085037514736907716028060389283216958023406798248589612422880017010122625074330896822884598928203526762542374320754497238754311795490750979936072886294852982356250753 (-2041797727357795929/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560020_4 : ReplayLeaf 128 9 := (decodeReplayLeaf 16 3547531234876921616962328700069264318485362503293769866011668065110563089102448394522975617609173689278736639551899776873310743944779108411825484763243182222480846290533869320844235936913985801416402630268426254439361186085257215929171340536545539 (-2042965011070711947/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560020_5 : ReplayLeaf 128 9 := (decodeReplayLeaf 16 3547528213432881814668694690966507933250221012162865840074129553595786135080211187166149780518208189765741135481856985545298679793497460023608405427540400115742509076024956672851619860428914673947223833409901338652721673416337408520913536114122881 (-1021481654639911221/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560020_6 : ReplayLeaf 128 9 := (decodeReplayLeaf 16 3547532485129627625586216054119183043447390570924049940858586513721221838892933471327485582548920828651390269715312047856479376582470510887436239889948626112052181379634490759139377175590576204303257473698444371952641740537975197257248024333262976 (-1021482861158284413/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560020_7 : ReplayLeaf 128 9 := (decodeReplayLeaf 16 3547400192765156763126165983534831987042896891508830601184619841532468036811335660355456815698412253034566417177435011690371520309337873379762672112754912909685059645254612532320553296069421573306243867466101551271343431724168124128766186657833091 (-2042889562770819471/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560020_8 : ReplayLeaf 128 9 := (decodeReplayLeaf 16 3545700213741811408587909502609355586774284390209770591318723599824603838888522718116950390447799655085624138393878754280701036527234952680193754558835562028950636644153169251130803698446325217328694466187403476563637117719114268476324808659009797 (-255238825505590329/62500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560020_9 : ReplayLeaf 128 9 := (decodeReplayLeaf 16 3545645984030681662484977040248464096194628613137462840762519596385750340757444336353878538345325965904847503799951080056495570362738384656477998473160916480154760667281924787181706649492333702850581660362867630963675016603910486120654178349187333 (-2041879345828204761/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560020_10 : ReplayLeaf 128 9 := (decodeReplayLeaf 16 3545747020077498670485696175602385563583525112728346811787163905467806999669686531420489287883488476914852087242161484967468936312410891116181536091226843760728929987948472673392910409559693372043904240382835675255955983729260518595846124790317317 (-8167750045372827/2000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560020_11 : ReplayLeaf 128 9 := (decodeReplayLeaf 16 3545787392821135115249581806688489988240367919197339212672550665225574197351206843939001394215793254194775135443410569601875304619706991042448281104288047322838697793876251308329898092422661610890958771387469690944255690103682606345663831844552965 (-2041960739500525971/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560020_12 : ReplayLeaf 128 9 := (decodeReplayLeaf 16 3537720267469263052016116081754837377440655900900361219611127006833331280110881527890007717595649260128387825002336437242379152029590455884751469344532936696133400196531980118756209776228249964271565868905997722949848736839526257395657036636848390 (-1018657528807263201/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560020_13 : ReplayLeaf 128 9 := (decodeReplayLeaf 16 3547057415148216367790019196975162913982853927511116509401602465366595341224886676416018187020414236339677946647518858170970352214227366527974181161623512053047361070462292897742200082471692899202410853930642690609844725151776511544796738925064321 (-20426921379792297/5000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560020_14 : ReplayLeaf 128 9 := (decodeReplayLeaf 16 3547475233974457688857788001343406482544312966252570969944121502609732203598277011923695653121181648848366869811385250273534249186127109557039013890569859554191227371551051431422010041608959190324781985305361847380871722671222642119963765461188872 (-40858655432760909/10000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560020_15 : ReplayLeaf 128 9 := (decodeReplayLeaf 16 3544778230511808848865049609285356706745550021001727332962731636594471277043225486444762023723557851233257324113735463160754395360136191580156074208405978274011937389897719899503198343779789450886184721864226847860411067770073461909427181326663942 (-2041379604336172071/500000000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560020 : ChartTree 128 9 :=
  .split 1 true
    (.split 2 true
      (.split 0 false
        (.split 2 false
          (.split 1 false
            (.split 0 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560020_0)
              (.leaf leaf_relativeHlawka320Band1BoxCap560020_1))
            (.split 0 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560020_2)
              (.leaf leaf_relativeHlawka320Band1BoxCap560020_3)))
          (.split 1 false
            (.leaf leaf_relativeHlawka320Band1BoxCap560020_4)
            (.leaf leaf_relativeHlawka320Band1BoxCap560020_5)))
        (.split 0 true
          (.split 2 false
            (.leaf leaf_relativeHlawka320Band1BoxCap560020_6)
            (.leaf leaf_relativeHlawka320Band1BoxCap560020_7))
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560020_8)
              (.leaf leaf_relativeHlawka320Band1BoxCap560020_9))
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560020_10)
              (.leaf leaf_relativeHlawka320Band1BoxCap560020_11)))))
      (.leaf leaf_relativeHlawka320Band1BoxCap560020_12))
    (.split 2 true
      (.split 0 false
        (.leaf leaf_relativeHlawka320Band1BoxCap560020_13)
        (.leaf leaf_relativeHlawka320Band1BoxCap560020_14))
      (.leaf leaf_relativeHlawka320Band1BoxCap560020_15))

private def supportIndex_relativeHlawka320Band1BoxCap560020 {n : ℕ} (start : ℕ) (h : start+n≤128)
    (j : Fin n) : Fin 128 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band1BoxCap560020_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560020.support (supportIndex_relativeHlawka320Band1BoxCap560020 0 (by decide) j)).witness).Valid supportGridRelative521d160n64 (521/361:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560020_through128 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560020.support (supportIndex_relativeHlawka320Band1BoxCap560020 64 (by decide) j)).witness).Valid supportGridRelative521d160n64 (521/361:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560020 : ∀ j, ((model_relativeHlawka320Band1BoxCap560020.support j).witness).Valid supportGridRelative521d160n64 (521/361:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560020 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560020_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560020 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560020_through128 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band1BoxCap560020_0_valid : leaf_relativeHlawka320Band1BoxCap560020_0.Valid model_relativeHlawka320Band1BoxCap560020 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560020) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560020_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560020_1_valid : leaf_relativeHlawka320Band1BoxCap560020_1.Valid model_relativeHlawka320Band1BoxCap560020 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560020) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560020_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560020_2_valid : leaf_relativeHlawka320Band1BoxCap560020_2.Valid model_relativeHlawka320Band1BoxCap560020 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560020) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560020_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560020_3_valid : leaf_relativeHlawka320Band1BoxCap560020_3.Valid model_relativeHlawka320Band1BoxCap560020 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560020) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560020_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560020_4_valid : leaf_relativeHlawka320Band1BoxCap560020_4.Valid model_relativeHlawka320Band1BoxCap560020 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560020) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka320Band1BoxCap560020_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560020_5_valid : leaf_relativeHlawka320Band1BoxCap560020_5.Valid model_relativeHlawka320Band1BoxCap560020 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560020) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560020_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560020_6_valid : leaf_relativeHlawka320Band1BoxCap560020_6.Valid model_relativeHlawka320Band1BoxCap560020 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560020) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560020_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560020_7_valid : leaf_relativeHlawka320Band1BoxCap560020_7.Valid model_relativeHlawka320Band1BoxCap560020 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560020) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560020_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560020_8_valid : leaf_relativeHlawka320Band1BoxCap560020_8.Valid model_relativeHlawka320Band1BoxCap560020 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560020) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560020_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560020_9_valid : leaf_relativeHlawka320Band1BoxCap560020_9.Valid model_relativeHlawka320Band1BoxCap560020 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560020) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560020_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560020_10_valid : leaf_relativeHlawka320Band1BoxCap560020_10.Valid model_relativeHlawka320Band1BoxCap560020 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560020) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560020_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560020_11_valid : leaf_relativeHlawka320Band1BoxCap560020_11.Valid model_relativeHlawka320Band1BoxCap560020 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560020) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560020_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560020_12_valid : leaf_relativeHlawka320Band1BoxCap560020_12.Valid model_relativeHlawka320Band1BoxCap560020 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560020) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560020_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560020_13_valid : leaf_relativeHlawka320Band1BoxCap560020_13.Valid model_relativeHlawka320Band1BoxCap560020 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560020) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560020_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560020_14_valid : leaf_relativeHlawka320Band1BoxCap560020_14.Valid model_relativeHlawka320Band1BoxCap560020 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560020) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560020_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560020_15_valid : leaf_relativeHlawka320Band1BoxCap560020_15.Valid model_relativeHlawka320Band1BoxCap560020 (((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560020) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560020_15 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560020 : tree_relativeHlawka320Band1BoxCap560020.Valid model_relativeHlawka320Band1BoxCap560020 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560020_0_valid,leaf_relativeHlawka320Band1BoxCap560020_1_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560020_2_valid,leaf_relativeHlawka320Band1BoxCap560020_3_valid⟩⟩,⟨leaf_relativeHlawka320Band1BoxCap560020_4_valid,leaf_relativeHlawka320Band1BoxCap560020_5_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560020_6_valid,leaf_relativeHlawka320Band1BoxCap560020_7_valid⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560020_8_valid,leaf_relativeHlawka320Band1BoxCap560020_9_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560020_10_valid,leaf_relativeHlawka320Band1BoxCap560020_11_valid⟩⟩⟩⟩,leaf_relativeHlawka320Band1BoxCap560020_12_valid⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560020_13_valid,leaf_relativeHlawka320Band1BoxCap560020_14_valid⟩,leaf_relativeHlawka320Band1BoxCap560020_15_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560020 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(521/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560020.orders model_relativeHlawka320Band1BoxCap560020.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560020,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560020.orders model_relativeHlawka320Band1BoxCap560020.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560020.orders model_relativeHlawka320Band1BoxCap560020.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560020.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560020_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560020_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560020_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560020_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560020_4_valid
    · exact cap_relativeHlawka320Band1BoxCap560020_5_valid
    · exact cap_relativeHlawka320Band1BoxCap560020_6_valid
    · exact cap_relativeHlawka320Band1BoxCap560020_7_valid
    · exact cap_relativeHlawka320Band1BoxCap560020_8_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560020.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560020.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560020,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560020.signs i (model_relativeHlawka320Band1BoxCap560020.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560020 p (13/4 : ℝ) (521/160:ℚ) (521/361:ℚ) supportGridRelative521d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative521d160n64,support_relativeHlawka320Band1BoxCap560020,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560020 valid_relativeHlawka320Band1BoxCap560020
private def model_relativeHlawka320Band1BoxCap560021 : ChartReplay 64 83 9 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative521d160n64 (by decide) (521/361:ℚ) 3203403458569213309094084087820736254460839387730698066406248052345348534098624718718504731332071668857014161277484060870263002610840693699931731307546944118361856455661517145285751405447043679963381388972839781563665217495191252070989174102322878882078381329729148368313002578077549287762099280970848549456295397070187654424309881207695738057918459612080577715631724956475117550312928098145036369027681143748586332129868052723135802571872029163525260015080231335347443922675561733096874262406344143718056554738595427228455460281919203932000125641364829673670604777725417568750238296792765034123955392422159639202736891719905596389722563287983520562288920068209455201822214942044594076997131136973034535919026709667389491480035744213047791860252033851350371111541605540539855062884799202003719102342862498778404402031757722235746097070790563769885728448150969729752926260079767637944475575028107058666760906930820648312080748013961140071978724146447377091563127488988848928036137304997712328609416535334270502587276842175780778308837220754665989975917508849251394768087636041556777593343970765366407827833692991228905270813975127936393269952346599192555712496086668156406799255983385434432656361268481535827811888308504229637727009577421501474042359759073050574192905090055949776331921889744756517332784865904209117996086010531111437690055295562754897847084172519525640007365575918799160090199953310556898966817866064170349402542972675794786578124933863432893383528521947114351007111671474302936984423897082899023223126655698576638324794608358632348820102153874817044641054850210632266339238604013645725138544504035714249447637831094368076823141863014926580033176035243565714668549028243007468918158190384643866722514655709255178612294456250681673432483805039832215684046548219759069129875355467847488537223038801769558859467521740855676747586500474937891400069768778563047557485161952712650716390876954830793887954388038528009079379898915373372367565539360070027698766916535785103771978860942611641119265663795994417477994286103980134576135635468412252789943005650586581170820281976621181298890441122037677068623991552399213925996091273725174020202 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560020_0,cap_relativeHlawka320Band1BoxCap560020_3,cap_relativeHlawka320Band1BoxCap560020_2,cap_relativeHlawka320Band1BoxCap560020_4,cap_relativeHlawka320Band1BoxCap560020_7,cap_relativeHlawka320Band1BoxCap560020_6,cap_relativeHlawka320Band1BoxCap560020_1,cap_relativeHlawka320Band1BoxCap560020_5,cap_relativeHlawka320Band1BoxCap560020_8]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560021_0 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3547050825274577368348970424531823099022727711906529193630072077276127479797400962012765668315119952209798843961560245083716324235624224912114752114128546523431711810420784996890382333513456264763017335860901239810366177421477484851931530804822272 (-2042688380384707021/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560021_1 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3545992798921985678718112251859045245109875527792651508187539042732584107803417297231912183291624879884032376075537280435838153985259844616056067789591801387813276107780754617674635005202824302448281471833904890453861960813772058048946272688042112 (-2042079082899769529/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560021_2 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3545115121522257682045925445753013839652960745834911154992830500035106942752047232561770475401666200035058407336812330343544862752110273450787001812179265813232539378139502220227108495489386969199798243477195811006313029013371177660169512661778691 (-2041573648447685371/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560021_3 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3537890744635134194569294745103950918399456175257064969906564900660245286639772108463768579652816898682163953173057425063323198504824232083588668133884135916421684167108953423247947069405959991376824031054000784038503500332088360906780991141765250 (-2037413210699337531/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560021_4 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3547537355905795257688071854873909756815916158856142145028471086623850376444974535520054976896380686721591777620284154903629338678252654385519022997395724427834513963186119077899187982981177100347316891348994641621428994649469696961776500686946565 (-2042968533868098981/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560021_5 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3547070204191523556949008410400183003419144470010542354984737361611242888848834834247010673096563418905131543328395554556868275733993419481866918949792436285858823237827778360040722556841568515562917013226090674901283381497609608880727275123106048 (-204269950013381447881/50000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560021_6 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3544922582605508265642961570652908840016213049413078776113184946446553202180623485509590691329177038935472910031318759544792914953997125722904450006461587351684302432721824190466219238933031197556779646257088851611211988165753564270169628798328960 (-2041462746498017179/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560021_7 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3546069533181826130115721639326860244200012007861897844748828533601022692929208214955870393972337483993271843464626491628252535826905856421726504284944513224583608307084411130134565026613446899458568528691530542823819706975108537368792331140169987 (-2042123224311616737/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560021_8 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3546823513704437976481981792583518029245609874750371162654567170149810438084455598841371555033941943065448987859408463580506714145928743078377067133588689139972960684662236159977587603917949319066013585704011697597147806492361351873000956336767235 (-40851149545222119/10000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560021_9 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3545117127135973859161765297981252082083677527732145584770922703617917678312423226072514336388297282726420408554765052126112261159332224183813254578787123007268381188748261902366889578925135627659942090569594903993108956342950369600059844138860803 (-204157476465493701/50000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560021_10 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3547201532819533408637259806360281835044168496121126162881777989989504969880513069586830942769209946023437541572121505292706896531582394074140148001883511831292898167743159364042528370998147315964046825604559424346392131685530904036834452964442242 (-2042775124194628831/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560021_11 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3546992349913633087825692769522187872835400789709238425112811032809750772194641540540321731473746228537841577291110450202968718302616098613295994023842346990028282213702642348721125638105241084579852418719649739836127451881540940109503398932611328 (-102132733523595689/25000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560021_12 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3545113584753306271190149720219026532449308302548005960956667255091767382544873574018571238750256236702021845044808188486511727840117294119383736935158376944736141948846992946228134584469618186137029764995874977746931792335953572150143263792046208 (-2041572730140879121/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560021_13 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3547342889516124020424712610520486681037956029379617630536918438810312543886104658905570972353723215611470316939134510070564375215311402269551007127025949075947637613402992369539552179580478840266525127693752733381294195912020616835481531201061123 (-510714138144438999/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560021_14 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3546625557025962369998105720271938414269150050601904151575474242101073329106086764049928729522881808714639881129539333689157664636254712039069330365988980905265017651918019645987848700510201818993918384163758799064005851845531169865277334399320194 (-40848868917228627/10000000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560021 : ChartTree 83 9 :=
  .split 2 false
    (.split 1 true
      (.split 0 true
        (.split 1 false
          (.split 0 false
            (.leaf leaf_relativeHlawka320Band1BoxCap560021_0)
            (.leaf leaf_relativeHlawka320Band1BoxCap560021_1))
          (.leaf leaf_relativeHlawka320Band1BoxCap560021_2))
        (.leaf leaf_relativeHlawka320Band1BoxCap560021_3))
      (.leaf leaf_relativeHlawka320Band1BoxCap560021_4))
    (.split 1 false
      (.split 0 true
        (.split 2 true
          (.split 1 true
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560021_5)
              (.leaf leaf_relativeHlawka320Band1BoxCap560021_6))
            (.leaf leaf_relativeHlawka320Band1BoxCap560021_7))
          (.split 1 true
            (.leaf leaf_relativeHlawka320Band1BoxCap560021_8)
            (.leaf leaf_relativeHlawka320Band1BoxCap560021_9)))
        (.leaf leaf_relativeHlawka320Band1BoxCap560021_10))
      (.split 0 true
        (.split 2 true
          (.split 0 false
            (.leaf leaf_relativeHlawka320Band1BoxCap560021_11)
            (.leaf leaf_relativeHlawka320Band1BoxCap560021_12))
          (.leaf leaf_relativeHlawka320Band1BoxCap560021_13))
        (.leaf leaf_relativeHlawka320Band1BoxCap560021_14)))

private def supportIndex_relativeHlawka320Band1BoxCap560021 {n : ℕ} (start : ℕ) (h : start+n≤83)
    (j : Fin n) : Fin 83 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band1BoxCap560021_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560021.support (supportIndex_relativeHlawka320Band1BoxCap560021 0 (by decide) j)).witness).Valid supportGridRelative521d160n64 (521/361:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560021_through83 : ∀ j : Fin 19, ((model_relativeHlawka320Band1BoxCap560021.support (supportIndex_relativeHlawka320Band1BoxCap560021 64 (by decide) j)).witness).Valid supportGridRelative521d160n64 (521/361:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560021 : ∀ j, ((model_relativeHlawka320Band1BoxCap560021.support j).witness).Valid supportGridRelative521d160n64 (521/361:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560021 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560021_through64 a
    rwa [hEq] at hValid
  by_cases ht83 : j.val<83
  · let a : Fin 19 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560021 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560021_through83 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band1BoxCap560021_0_valid : leaf_relativeHlawka320Band1BoxCap560021_0.Valid model_relativeHlawka320Band1BoxCap560021 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560021) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560021_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560021_1_valid : leaf_relativeHlawka320Band1BoxCap560021_1.Valid model_relativeHlawka320Band1BoxCap560021 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560021) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560021_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560021_2_valid : leaf_relativeHlawka320Band1BoxCap560021_2.Valid model_relativeHlawka320Band1BoxCap560021 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560021) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560021_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560021_3_valid : leaf_relativeHlawka320Band1BoxCap560021_3.Valid model_relativeHlawka320Band1BoxCap560021 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560021) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560021_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560021_4_valid : leaf_relativeHlawka320Band1BoxCap560021_4.Valid model_relativeHlawka320Band1BoxCap560021 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560021) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560021_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560021_5_valid : leaf_relativeHlawka320Band1BoxCap560021_5.Valid model_relativeHlawka320Band1BoxCap560021 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560021) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560021_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560021_6_valid : leaf_relativeHlawka320Band1BoxCap560021_6.Valid model_relativeHlawka320Band1BoxCap560021 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560021) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560021_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560021_7_valid : leaf_relativeHlawka320Band1BoxCap560021_7.Valid model_relativeHlawka320Band1BoxCap560021 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560021) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560021_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560021_8_valid : leaf_relativeHlawka320Band1BoxCap560021_8.Valid model_relativeHlawka320Band1BoxCap560021 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560021) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 1 true false) leaf_relativeHlawka320Band1BoxCap560021_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560021_9_valid : leaf_relativeHlawka320Band1BoxCap560021_9.Valid model_relativeHlawka320Band1BoxCap560021 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560021) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560021_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560021_10_valid : leaf_relativeHlawka320Band1BoxCap560021_10.Valid model_relativeHlawka320Band1BoxCap560021 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560021) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560021_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560021_11_valid : leaf_relativeHlawka320Band1BoxCap560021_11.Valid model_relativeHlawka320Band1BoxCap560021 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560021) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560021_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560021_12_valid : leaf_relativeHlawka320Band1BoxCap560021_12.Valid model_relativeHlawka320Band1BoxCap560021 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560021) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560021_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560021_13_valid : leaf_relativeHlawka320Band1BoxCap560021_13.Valid model_relativeHlawka320Band1BoxCap560021 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560021) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560021_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560021_14_valid : leaf_relativeHlawka320Band1BoxCap560021_14.Valid model_relativeHlawka320Band1BoxCap560021 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560021) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560021_14 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560021 : tree_relativeHlawka320Band1BoxCap560021.Valid model_relativeHlawka320Band1BoxCap560021 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560021_0_valid,leaf_relativeHlawka320Band1BoxCap560021_1_valid⟩,leaf_relativeHlawka320Band1BoxCap560021_2_valid⟩,leaf_relativeHlawka320Band1BoxCap560021_3_valid⟩,leaf_relativeHlawka320Band1BoxCap560021_4_valid⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560021_5_valid,leaf_relativeHlawka320Band1BoxCap560021_6_valid⟩,leaf_relativeHlawka320Band1BoxCap560021_7_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560021_8_valid,leaf_relativeHlawka320Band1BoxCap560021_9_valid⟩⟩,leaf_relativeHlawka320Band1BoxCap560021_10_valid⟩,⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560021_11_valid,leaf_relativeHlawka320Band1BoxCap560021_12_valid⟩,leaf_relativeHlawka320Band1BoxCap560021_13_valid⟩,leaf_relativeHlawka320Band1BoxCap560021_14_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560021 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(521/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560021.orders model_relativeHlawka320Band1BoxCap560021.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560021,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560021.orders model_relativeHlawka320Band1BoxCap560021.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560021.orders model_relativeHlawka320Band1BoxCap560021.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560021.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560020_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560020_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560020_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560020_4_valid
    · exact cap_relativeHlawka320Band1BoxCap560020_7_valid
    · exact cap_relativeHlawka320Band1BoxCap560020_6_valid
    · exact cap_relativeHlawka320Band1BoxCap560020_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560020_5_valid
    · exact cap_relativeHlawka320Band1BoxCap560020_8_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560021.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560021.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560021,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560021.signs i (model_relativeHlawka320Band1BoxCap560021.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560021 p (13/4 : ℝ) (521/160:ℚ) (521/361:ℚ) supportGridRelative521d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative521d160n64,support_relativeHlawka320Band1BoxCap560021,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560021 valid_relativeHlawka320Band1BoxCap560021
private def model_relativeHlawka320Band1BoxCap560022 : ChartReplay 64 131 9 where
  parameters := θ
  orders := ![![0,2,1],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative521d160n64 (by decide) (521/361:ℚ) 14291799391114716672871047811398581104189740919864788758154804018039717333106831497529881778284056309214573529565227803940653356620446937925959689507148259602178128304950437633755273009383024913164219840932139778214875335439034976141004315071600339791706727910281118153494061096547629329149825878707574858464646267044714079927051989561227884129523906221818131467988659609544029411315902456885720476391148630905526147063142899226777623114619940627400332403938194576829479022350360852828177078340068386138649617273528158835433872081383168951617714567189802852560675090610780522207381336628925104405340814003758208270513266605242416221420724450466801406862648246440213592993194817559927457686719258153646829396197631582044716431366694119426588997661735681334051761619026974844714896302469286736035763459948624966037686732583233546400370063145506736911487670839783994044581507169653061739766845213034436154123367906535495696320910041392541815888866138851559740081729439968077779513502190531190600875902163909560614146954668172982517946335257266825125366822997246053573663281698544784145556875127235524350376309486180342733502672704246808232741441864161456994815340571559446860640154045625652014473439296257993173189412720127800350483232161215711832181699630704792640227973075834462116127097275167325860382849261917197270226093882600266024517004875520806980998268669675583688393435860584834267006504855297854762358170080055096441991499662828463505476150696345394416940987483741239187223382869829461241160050414833338002108938496638831959619299807367501988532438097446784172504310089903295460703060926123463627232543221525298630624992648682076645562513546847027578462118701351546313654089093099643924874984225412478811809749244832422466201015885763709983371448193807591821507356612501009561003480777760892980460260509845214437569668832499321405011632683837358445525791447040154884621657454417384006769931340668261196576427290973750735100587839575499515908305334947369086984260358837252053252249985923222144348009281190306135504676250668277599378168969815180273906781686856681665727105427236175046874198641739280838116930272831789767204129295960729006803271540482708435316762037623683296576138106082284703913127130683979398486052158725585536461973120969476906922218118232601304370569635988256818845156679218055839760106363002255068085051585103844665303885502786379862972639536770674673872986472209183144566233914806868209177976900519585273415630048993676162539965282049187053412206686793153553523980284465566167938385075858334228418186949187171449330804653836885101190071101129099424589749455135816820762076516859525775798061629816322304156305631791347826680665015481417073141022199301945518650371304529219392573644468424308226998738748327650459270413359434866430940030209017728809694790922223773073808313860047185328283140775586660405903428392491822761396283668425592730628757603171111048612454582159566608051866234014864842570225031092311843506735547689990896877080945353143345396829900893255126519141099065853913104122477743340442314979433208287217919985996054146812458180970665541430280594294357074553683660025922298226336150438412355803589584695127817050895133088681889760361709403810187949811622041244059734620360076652620213134896303154795825999552323675139495831020238450039532793751110104791940865861314405832768192231204076780459945711180389458743030450658661812548267877885548256231618375 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560020_0,cap_relativeHlawka320Band1BoxCap560020_2,cap_relativeHlawka320Band1BoxCap560020_4,cap_relativeHlawka320Band1BoxCap560020_1,cap_relativeHlawka320Band1BoxCap560020_5,cap_relativeHlawka320Band1BoxCap560020_7,cap_relativeHlawka320Band1BoxCap560020_6,cap_relativeHlawka320Band1BoxCap560020_3,cap_relativeHlawka320Band1BoxCap560020_8]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560022_0 : ReplayLeaf 131 9 := (decodeReplayLeaf 16 3545917314914850686155079683170972778394166046903478741615310561215058189044359815630047372414342304788172702315477641781132236911203365358692190848063530855232738926434450122955893173024176679560336528775057853735552557280384960255909003924832512 (-1021017794244059309/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560022_1 : ReplayLeaf 131 9 := (decodeReplayLeaf 16 3545851963164022290528284823799098414142809745421554869603234946039929749601611042727704597238277310332238677895726779755677786477454478584533000955619307981748465045328872424331408625580593157026097915577948241363556501804734882729608037282316544 (-408399585959920437/100000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560022_2 : ReplayLeaf 131 9 := (decodeReplayLeaf 16 3547538580111570568628616905123990206671166872687524456183983027555402568956969630090207419427316041666893693786003794729394757158655205268195120335066130591744856229827909311808340974309955179792743263241210363439404976826676305886714369013530752 (-2042969256572907447/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560022_3 : ReplayLeaf 131 9 := (decodeReplayLeaf 16 3545744832135262592772519192744410810943378305860832246400154106047666042198868289585498977712746101660162130139457713997856974311789339871056144888306909513644918003953857507626558204818998592652235456388776853930843533476723597701206928020177152 (-40838725144225773/10000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560022_4 : ReplayLeaf 131 9 := (decodeReplayLeaf 16 3545635382929611031434894849350795368672621757877440553810142709063284221526900453588312543862008752575710001894888224840348464572771978100608696925799786136598181849336701158932496881696859377602358853379582605751885661848298502723877170965610752 (-2041873272913265103/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560022_5 : ReplayLeaf 131 9 := (decodeReplayLeaf 16 3547465778938367988697068022079674431618265788814335560076297165878853862397552853778127424614740284850971158501969968656724596759792600817426066808196669458900204507561218523372411906055736346112186116344726018720700535790411247763748328975859969 (-10214636634582291/2500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560022_6 : ReplayLeaf 131 9 := (decodeReplayLeaf 16 3545884495781314423362215125507465464021508438550442773013492639969764708335675008883434338311331288636471800640660592959752531700685854535260910790358147605857297526728712969446874768987065624109580383303464687295992573797801495697572657625268480 (-1021008349974795609/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560022_7 : ReplayLeaf 131 9 := (decodeReplayLeaf 16 3545492880168039321763442460126536561850150460386759866409316652400797816155506659524141637818154864358353591038888809408898775510881579908172631013504966876967770131808677858370222503755425071230506320277492205568114823976710781312678081589321856 (-1020895570025811687/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560022_8 : ReplayLeaf 131 9 := (decodeReplayLeaf 16 3547511777819182126290629324743795097313733211070528662410210423983723615850795195713997433841554752804643984929391079445561064460315917503270289918595999828783899460505480988264182914525104992481628834726434517721148450444337717522426012241199362 (-10214769127439967/2500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560022_9 : ReplayLeaf 131 9 := (decodeReplayLeaf 16 3546032390257680563627234227817643227413136858022660548172100414300715790670474629213242317293164879768197967788757197723119273638450193039826674583103320706898186599015229416690107252547887846615438991857247814846485078936443122217698698165715200 (-1021050928771031349/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560022_10 : ReplayLeaf 131 9 := (decodeReplayLeaf 16 3545817112369838352598168109723140270485349173577072952989581182351302451693927172298501994575173495607029651163281046759190108005067590500582195664895747879715911605900462853597085272115699095704427831207299666980755345225560573232570117096964353 (-2041977869521660619/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560022_11 : ReplayLeaf 131 9 := (decodeReplayLeaf 16 3545964173344400686139813263883081249724674207437226424326693139653644963306711151571720827917460573406308077236825784672296558569018609393465683171732339735606195099097166842360840189457044564315088649130826852808306792795904026062224963282370816 (-102103128439528059/25000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560022_12 : ReplayLeaf 131 9 := (decodeReplayLeaf 16 3545985427640405381812998759221936016480748672579043955605928707130194719220318023524237272678355008655689235510871435748824333880467425781742963965047972240995688296366194135240025776199148010013025645150942074438971880406306140849602759712014593 (-2042074857043398821/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560022_13 : ReplayLeaf 131 9 := (decodeReplayLeaf 16 3543895239538080003860446096090257358051815896048841032264369126933072037396389858957722586542809820068589637718676527803812689679315058599911920505128688721800562645308845699310048222493698300190957030447524966349092121410393766682857390968189058 (-2040871086973727429/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560022_14 : ReplayLeaf 131 9 := (decodeReplayLeaf 16 3547137379227547971269917824523710172730491753263464154429554195988940735129130668000196220825853718546676952316763725213784301814922464727734947444297419542048712792127983315497446733362551906355765159976761405215972477664315964737893242029441286 (-63835569510132617/15625000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560022_15 : ReplayLeaf 131 9 := (decodeReplayLeaf 16 3547527353884146395917609240879808981527119447961698381955422067252942917341899911507194773094668598065921770800483482390216669090330339148579047747774318400728502840011905697047321179424444246355252186360536277192643843238675826232374507430183170 (-2042962775147008923/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560022_16 : ReplayLeaf 131 9 := (decodeReplayLeaf 16 3543254797589347329322157847470031110924351796460745770482536869254514847659993973139479064192150719813005725145286071107937292750761105485269907944079030016406093947077744857663533612848813184395034668503203853721974477560203719470956030517325954 (-4081004626415289/1000000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560022 : ChartTree 131 9 :=
  .split 1 true
    (.split 0 true
      (.split 2 true
        (.split 1 false
          (.split 0 false
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560022_0)
              (.leaf leaf_relativeHlawka320Band1BoxCap560022_1))
            (.leaf leaf_relativeHlawka320Band1BoxCap560022_2))
          (.split 0 false
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560022_3)
              (.leaf leaf_relativeHlawka320Band1BoxCap560022_4))
            (.leaf leaf_relativeHlawka320Band1BoxCap560022_5)))
        (.split 2 false
          (.split 1 false
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560022_6)
              (.leaf leaf_relativeHlawka320Band1BoxCap560022_7))
            (.leaf leaf_relativeHlawka320Band1BoxCap560022_8))
          (.split 1 false
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560022_9)
              (.leaf leaf_relativeHlawka320Band1BoxCap560022_10))
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560022_11)
              (.leaf leaf_relativeHlawka320Band1BoxCap560022_12)))))
      (.leaf leaf_relativeHlawka320Band1BoxCap560022_13))
    (.split 2 false
      (.leaf leaf_relativeHlawka320Band1BoxCap560022_14)
      (.split 0 true
        (.leaf leaf_relativeHlawka320Band1BoxCap560022_15)
        (.leaf leaf_relativeHlawka320Band1BoxCap560022_16)))

private def supportIndex_relativeHlawka320Band1BoxCap560022 {n : ℕ} (start : ℕ) (h : start+n≤131)
    (j : Fin n) : Fin 131 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band1BoxCap560022_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560022.support (supportIndex_relativeHlawka320Band1BoxCap560022 0 (by decide) j)).witness).Valid supportGridRelative521d160n64 (521/361:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560022_through128 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560022.support (supportIndex_relativeHlawka320Band1BoxCap560022 64 (by decide) j)).witness).Valid supportGridRelative521d160n64 (521/361:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560022_through131 : ∀ j : Fin 3, ((model_relativeHlawka320Band1BoxCap560022.support (supportIndex_relativeHlawka320Band1BoxCap560022 128 (by decide) j)).witness).Valid supportGridRelative521d160n64 (521/361:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560022 : ∀ j, ((model_relativeHlawka320Band1BoxCap560022.support j).witness).Valid supportGridRelative521d160n64 (521/361:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560022 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560022_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560022 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560022_through128 a
    rwa [hEq] at hValid
  by_cases ht131 : j.val<131
  · let a : Fin 3 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560022 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560022_through131 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band1BoxCap560022_0_valid : leaf_relativeHlawka320Band1BoxCap560022_0.Valid model_relativeHlawka320Band1BoxCap560022 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560022) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560022_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560022_1_valid : leaf_relativeHlawka320Band1BoxCap560022_1.Valid model_relativeHlawka320Band1BoxCap560022 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560022) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560022_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560022_2_valid : leaf_relativeHlawka320Band1BoxCap560022_2.Valid model_relativeHlawka320Band1BoxCap560022 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560022) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560022_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560022_3_valid : leaf_relativeHlawka320Band1BoxCap560022_3.Valid model_relativeHlawka320Band1BoxCap560022 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560022) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560022_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560022_4_valid : leaf_relativeHlawka320Band1BoxCap560022_4.Valid model_relativeHlawka320Band1BoxCap560022 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560022) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560022_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560022_5_valid : leaf_relativeHlawka320Band1BoxCap560022_5.Valid model_relativeHlawka320Band1BoxCap560022 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560022) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560022_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560022_6_valid : leaf_relativeHlawka320Band1BoxCap560022_6.Valid model_relativeHlawka320Band1BoxCap560022 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560022) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false false).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560022_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560022_7_valid : leaf_relativeHlawka320Band1BoxCap560022_7.Valid model_relativeHlawka320Band1BoxCap560022 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560022) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560022_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560022_8_valid : leaf_relativeHlawka320Band1BoxCap560022_8.Valid model_relativeHlawka320Band1BoxCap560022 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560022) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560022_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560022_9_valid : leaf_relativeHlawka320Band1BoxCap560022_9.Valid model_relativeHlawka320Band1BoxCap560022 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560022) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560022_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560022_10_valid : leaf_relativeHlawka320Band1BoxCap560022_10.Valid model_relativeHlawka320Band1BoxCap560022 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560022) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560022_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560022_11_valid : leaf_relativeHlawka320Band1BoxCap560022_11.Valid model_relativeHlawka320Band1BoxCap560022 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560022) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560022_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560022_12_valid : leaf_relativeHlawka320Band1BoxCap560022_12.Valid model_relativeHlawka320Band1BoxCap560022 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560022) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560022_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560022_13_valid : leaf_relativeHlawka320Band1BoxCap560022_13.Valid model_relativeHlawka320Band1BoxCap560022 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560022) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560022_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560022_14_valid : leaf_relativeHlawka320Band1BoxCap560022_14.Valid model_relativeHlawka320Band1BoxCap560022 (((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560022) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560022_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560022_15_valid : leaf_relativeHlawka320Band1BoxCap560022_15.Valid model_relativeHlawka320Band1BoxCap560022 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560022) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560022_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560022_16_valid : leaf_relativeHlawka320Band1BoxCap560022_16.Valid model_relativeHlawka320Band1BoxCap560022 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560022) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560022_16 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560022 : tree_relativeHlawka320Band1BoxCap560022.Valid model_relativeHlawka320Band1BoxCap560022 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560022_0_valid,leaf_relativeHlawka320Band1BoxCap560022_1_valid⟩,leaf_relativeHlawka320Band1BoxCap560022_2_valid⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560022_3_valid,leaf_relativeHlawka320Band1BoxCap560022_4_valid⟩,leaf_relativeHlawka320Band1BoxCap560022_5_valid⟩⟩,⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560022_6_valid,leaf_relativeHlawka320Band1BoxCap560022_7_valid⟩,leaf_relativeHlawka320Band1BoxCap560022_8_valid⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560022_9_valid,leaf_relativeHlawka320Band1BoxCap560022_10_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560022_11_valid,leaf_relativeHlawka320Band1BoxCap560022_12_valid⟩⟩⟩⟩,leaf_relativeHlawka320Band1BoxCap560022_13_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560022_14_valid,⟨leaf_relativeHlawka320Band1BoxCap560022_15_valid,leaf_relativeHlawka320Band1BoxCap560022_16_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560022 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(521/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560022.orders model_relativeHlawka320Band1BoxCap560022.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560022,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560022.orders model_relativeHlawka320Band1BoxCap560022.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560022.orders model_relativeHlawka320Band1BoxCap560022.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560022.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560020_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560020_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560020_4_valid
    · exact cap_relativeHlawka320Band1BoxCap560020_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560020_5_valid
    · exact cap_relativeHlawka320Band1BoxCap560020_7_valid
    · exact cap_relativeHlawka320Band1BoxCap560020_6_valid
    · exact cap_relativeHlawka320Band1BoxCap560020_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560020_8_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560022.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560022.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560022,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560022.signs i (model_relativeHlawka320Band1BoxCap560022.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560022 p (13/4 : ℝ) (521/160:ℚ) (521/361:ℚ) supportGridRelative521d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative521d160n64,support_relativeHlawka320Band1BoxCap560022,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560022 valid_relativeHlawka320Band1BoxCap560022
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (13/4 : ℝ)≤p) (hb : p≤(521/160 : ℝ)) (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,0,2],![2,0,1]],![![0,2,1],![1,0,2],![2,1,0]],![![0,2,1],![1,2,0],![2,0,1]]]
    let E : Fin 3 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560020 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560021 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560022 p ha hb X h he ht

#print axioms solution
