-- Prove2me | solution 1 for Hlawka330.b0r4
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:54:32.538815+00:00
-- url     : https://prove2.me/submissions/d18fc18a-36e0-4377-81f2-44503c2d7126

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

def gridExponentsRelative529d160n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10224757262504, 10224757262507), (10451018902463, 10451018902466), (10678771966177, 10678771966180),
  (10908003803812, 10908003803815), (11138702057891, 11138702057894), (11370854652384, 11370854652387), (11604449782358, 11604449782361),
  (11839475904142, 11839475904145), (12075921725989, 12075921725992), (12313776199190, 12313776199193), (12553028509620, 12553028509623),
  (12793668069685, 12793668069688), (13035684510651, 13035684510654), (13279067675328, 13279067675331), (13523807611089, 13523807611092),
  (13769894563204, 13769894563207), (14017318968478, 14017318968481), (14266071449158, 14266071449161), (14516142807122, 14516142807125),
  (14767524018301, 14767524018304), (15020206227355, 15020206227358), (15274180742558, 15274180742561), (15529439030906, 15529439030909),
  (15785972713425, 15785972713428), (16043773560661, 16043773560664), (16302833488366, 16302833488369), (16563144553337, 16563144553340),
  (16824698949439, 16824698949442), (17087489003762, 17087489003765), (17351507172945, 17351507172948), (17616746039622, 17616746039625),
  (17883198309017, 17883198309020), (18150856805655, 18150856805658), (18419714470200, 18419714470203), (18689764356406, 18689764356409),
  (18960999628179, 18960999628182), (19233413556744, 19233413556747), (19506999517911, 19506999517914), (19781750989438, 19781750989441),
  (20057661548487, 20057661548490), (20334724869162, 20334724869165), (20612934720140, 20612934720143), (20892284962371, 20892284962374),
  (21172769546862, 21172769546865), (21454382512536, 21454382512539), (21737117984151, 21737117984154), (22020970170300, 22020970170303),
  (22305933361464, 22305933361467), (22592001928135, 22592001928138), (22879170318994, 22879170318997), (23167433059145, 23167433059148),
  (23456784748413, 23456784748416), (23747220059678, 23747220059681), (24038733737277, 24038733737280), (24331320595446, 24331320595449),
  (24624975516807, 24624975516810), (24919693450902, 24919693450905), (25215469412776, 25215469412779), (25512298481593, 25512298481596),
  (25810175799295, 25810175799298), (26109096569302, 26109096569305), (26409056055248, 26409056055251), (26710049579752, 26710049579755),
  (27012072523221, 27012072523224)
]

def supportGridRelative529d160n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative529d160n64[i.val]!⟩

theorem supportGridValidRelative529d160n64 : supportGridRelative529d160n64.Valid (529/369:ℚ) (529/369:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (33/10 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2337330834347/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (806462920343/5000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12337330834347/10000000000000 : ℝ) ^ (33/10 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12337330834347/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(33/10:ℚ)) ⟨12337330834347, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13950256675033/10000000000000 : ℝ) ^ (33/10 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13950256675033/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(33/10:ℚ)) ⟨13950256675033, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (33/10 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(119913/100000:ℚ),(444903/200000:ℚ),(22401/31250:ℚ),(2337330834347/10000000000000:ℚ),(806462920343/5000000000000:ℚ)⟩
private def cap_relativeHlawka330Band0Box0040_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1250000000507/1250000000000:ℚ),(1245071/100000000:ℚ),(126821/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0040_0_valid : cap_relativeHlawka330Band0Box0040_0.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0040_0) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0040_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126821/50000000:ℚ),(126821/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0040_1_valid : cap_relativeHlawka330Band0Box0040_1.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0040_1) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0040_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1995042851887/2000000000000:ℚ),(2236501/100000000:ℚ),(253457/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0040_2_valid : cap_relativeHlawka330Band0Box0040_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0040_2) (p:=(33/10:ℚ)) (caps:=![⟨(10466537721/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0040_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1995042851887/2000000000000:ℚ),(253457/100000000:ℚ),(2236501/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0040_3_valid : cap_relativeHlawka330Band0Box0040_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0040_3) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0040_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4975233367139/5000000000000:ℚ),(1746/78125:ℚ),(1746/78125:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0040_4_valid : cap_relativeHlawka330Band0Box0040_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0040_4) (p:=(33/10:ℚ)) (caps:=![⟨(10466537721/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0040_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1250000000507/1250000000000:ℚ),(1245071/100000000:ℚ),(1245071/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0040_5_valid : cap_relativeHlawka330Band0Box0040_5.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0040_5) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0040_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(623450891749/625000000000:ℚ),(155521/12500000:ℚ),(2236501/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0040_6_valid : cap_relativeHlawka330Band0Box0040_6.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0040_6) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0040_7 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1250000000507/1250000000000:ℚ),(126821/50000000:ℚ),(1245071/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0040_7_valid : cap_relativeHlawka330Band0Box0040_7.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0040_7) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0040_8 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(623450891749/625000000000:ℚ),(2236501/100000000:ℚ),(155521/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0040_8_valid : cap_relativeHlawka330Band0Box0040_8.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0040_8) (p:=(33/10:ℚ)) (caps:=![⟨(10466537721/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band0Box0040 : ChartReplay 64 94 9 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative529d160n64 (by decide) (529/369:ℚ) 941413216383731522027745298913398243242408705712603747575609458590178338006786469383970399037332369903469877928553821608781276727674390335640985475272145888296554583784965899387054113511867622998674560751313296318266087074730492710227300965172229603669967433993490440759356014918976232177726959386368063291015999533771104377229201739100206438333916058533846982798470063931728323990698360717516227508473552793537042071088767827999784945461419309626316260435523272845241160147348905096416734716603651404743634897943350022770531616971976260038843741050031961239229369807676450400331084726015478200003904667641377416331381853765667662021802872725047754692906324533310396235201758735625160246680815326740447798921935140493953621655136348547230595922530130043305718513068782592694578085789545843328618037501170651762677378728666096142754349990280525404381434304141170214512048813542374878372736448687496002765251092325061613743873223381639897251917832391518731771748075902966457992818808457941345694631954396921038062339323646467865938126248038606830064244915082215428682990573115236712073132166456323547216392229884657758668638231907844028122616263085275744630239811781202586050904199591709554398081456074741682006468520680872042732040208050546285549409494404562381237577399319721586597595179698575391579272459830290120033101353146010970939816397781799037835674458130067970845089768207709631641572227178867699999518139201210060746395191545591684310508475127201790202400358233779271426949338684073589772320654351510654089767536624093852161450999995038150447596842059706055155072347677659470439187329845326621057388111573908521043698700016937826911693638947930210800175049669256099133727278878788848498918998051656600764891948801822861978294184220387770617137518906457033196282819853695950691903324309897413174538179868405603638827669845278296266703343757826810081901013133351233047824301575683313469686722109312450085916786933213590534389536541557529968355074062782528666653521965936249372132471778599497471897052747508230423223281513534516574970479930157488365091126196898870830937111238658512519183792258146869862411269122759840866691890615354593386111976139926357323198960890731904750986424214442108275115485579723696260748101758550681456356408432639932967670287214387425565232134896696524052055059021704691225925088501089647081901362437988189861096257528446554021636279666565423406659190018623474650633283786998974625442628907758578171 j.val
  caps := ![cap_relativeHlawka330Band0Box0040_0,cap_relativeHlawka330Band0Box0040_1,cap_relativeHlawka330Band0Box0040_2,cap_relativeHlawka330Band0Box0040_3,cap_relativeHlawka330Band0Box0040_4,cap_relativeHlawka330Band0Box0040_5,cap_relativeHlawka330Band0Box0040_6,cap_relativeHlawka330Band0Box0040_7,cap_relativeHlawka330Band0Box0040_8]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0040_0 : ReplayLeaf 94 9 := (decodeReplayLeaf 16 3641732280383931817597875947930026568832541997842796914106875393374974967363569793066172051525920003684685102140441474975546421650891176484483127563044461329225705458770172560276564707847447971712023537473069359499836552725916694060626752405930240 (-2097213870842914911/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0040_1 : ReplayLeaf 94 9 := (decodeReplayLeaf 16 3641668986340682025308893841758667183247071652777075602186891195587516814212860097975914334123571076751470275634700802034920616785541711761149977534535013048566364073109564714848845284385905819871120733720141863517039233353883774249838635322208387 (-419435486062478391/100000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0040_2 : ReplayLeaf 94 9 := (decodeReplayLeaf 16 3641807321593232485549943968756708584847788879230894751025911669784735674267294040665190195037442218575823026549126445420650203868040244128149617923250180363754535518432239535093399580967755856597362956210666327255308014526298984048895622384787587 (-419451413130854823/100000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0040_3 : ReplayLeaf 94 9 := (decodeReplayLeaf 16 3641777133199764946557681017825525858546854266440455357495838600989667324823416124410957367035992538352246801061694693302657080786289698634760805811813464033480889195660257525603201681779286635129758906684977224129988144495048575277493698095923331 (-419447947626526953/100000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0040_4 : ReplayLeaf 94 9 := (decodeReplayLeaf 16 3641718006665536266269393199260487364434466079951545602418629164272327154009731486966994379676242445789358423921310289143018643217446422845073104120586464884944779122133909345761542023246702184813977142444384964827796680542802664210104935553740929 (-2097205630984541451/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0040_5 : ReplayLeaf 94 9 := (decodeReplayLeaf 16 3641698575654727690522536775321220790496611120055263700011434595496098981426259295562970662663865237968695988973872903496727084682649427310906603354667114478483568999504080690165303506222097783713167448833069998738592581780919173592042612183257217 (-2097194427222089949/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0040_6 : ReplayLeaf 94 9 := (decodeReplayLeaf 16 3642019161286133168177290999313979612639918839750459034345830672423052756204561083379212343742992330375674816396721835018308620583278550309044782873832225780761069627731736546971877821927495145193535246052864566025970359937515301514721025010598148 (-419475810655673061/100000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0040_7 : ReplayLeaf 94 9 := (decodeReplayLeaf 16 3640118438562655230062199087931694800990487702246479237811098208058503662998833360269858046632669357999631003608564272583884118753652955218558498250182027111235350784332910077015576207204886865072704693870698545821400185668650202495693992168161540 (-2096284457465981931/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0040_8 : ReplayLeaf 94 9 := (decodeReplayLeaf 16 3640272975006523043950367056366493130630473318811058364553906735740304476294947652046889580673162394806150497366817994658863240744219832489990585756623921601414148761642334282994440282142534933263898393528200312284954124441103063266859419338703108 (-20963734635757671/5000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0040_9 : ReplayLeaf 94 9 := (decodeReplayLeaf 16 3632589833517031461962983047870648305756580999468499304933176823412953120357983628160949917105603866462510453425023484007218661161009967451426296624000254873603712585277391358865990003232039306676733322341473065994258262290617013056602235725840645 (-1045974425480731221/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0040_10 : ReplayLeaf 94 9 := (decodeReplayLeaf 16 3641974074047917230858499721392348094029090931995624854279192359680974961116636952694114387252397458198164341285684418629327522991085013033354504329892574895177255214900363574294451709047735104934328366082964482508838001681555629194012650152423553 (-131084567318969601/31250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0040_11 : ReplayLeaf 94 9 := (decodeReplayLeaf 16 3641779633705177630680197486581053408512311472526397199400871811440998585002735086559901514678847814310956174895827077797718267461626316421419090688641928838398628199805180142735450488824575032592367019716272285797811868099147322437600578432565512 (-131077569853644189/31250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0040_12 : ReplayLeaf 94 9 := (decodeReplayLeaf 16 3630962186822124082905568237712950681165140193863173948321558114472102438755603018084008014111603118896040240097414293277860350214980684897082105840838281148921113263196283996491375517203876858414714878170501380715796661381808551390857441885454600 (-1045505774263636701/250000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0040 : ChartTree 94 9 :=
  .split 1 true
    (.split 2 true
      (.split 0 true
        (.split 1 false
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band0Box0040_0)
            (.leaf leaf_relativeHlawka330Band0Box0040_1))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band0Box0040_2)
            (.leaf leaf_relativeHlawka330Band0Box0040_3)))
        (.split 0 false
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band0Box0040_4)
            (.leaf leaf_relativeHlawka330Band0Box0040_5))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band0Box0040_6)
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band0Box0040_7)
              (.leaf leaf_relativeHlawka330Band0Box0040_8)))))
      (.leaf leaf_relativeHlawka330Band0Box0040_9))
    (.split 0 false
      (.leaf leaf_relativeHlawka330Band0Box0040_10)
      (.split 2 true
        (.leaf leaf_relativeHlawka330Band0Box0040_11)
        (.leaf leaf_relativeHlawka330Band0Box0040_12)))

private def supportIndex_relativeHlawka330Band0Box0040 {n : ℕ} (start : ℕ) (h : start+n≤94)
    (j : Fin n) : Fin 94 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box0040_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0040.support (supportIndex_relativeHlawka330Band0Box0040 0 (by decide) j)).witness).Valid supportGridRelative529d160n64 (529/369:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0040_through94 : ∀ j : Fin 30, ((model_relativeHlawka330Band0Box0040.support (supportIndex_relativeHlawka330Band0Box0040 64 (by decide) j)).witness).Valid supportGridRelative529d160n64 (529/369:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0040 : ∀ j, ((model_relativeHlawka330Band0Box0040.support j).witness).Valid supportGridRelative529d160n64 (529/369:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0040 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0040_through64 a
    rwa [hEq] at hValid
  by_cases ht94 : j.val<94
  · let a : Fin 30 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0040 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0040_through94 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box0040_0_valid : leaf_relativeHlawka330Band0Box0040_0.Valid model_relativeHlawka330Band0Box0040 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0040) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band0Box0040_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0040_1_valid : leaf_relativeHlawka330Band0Box0040_1.Valid model_relativeHlawka330Band0Box0040 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0040) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band0Box0040_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0040_2_valid : leaf_relativeHlawka330Band0Box0040_2.Valid model_relativeHlawka330Band0Box0040 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0040) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band0Box0040_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0040_3_valid : leaf_relativeHlawka330Band0Box0040_3.Valid model_relativeHlawka330Band0Box0040 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0040) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band0Box0040_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0040_4_valid : leaf_relativeHlawka330Band0Box0040_4.Valid model_relativeHlawka330Band0Box0040 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0040) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 0 false false).bisect 1 false false) leaf_relativeHlawka330Band0Box0040_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0040_5_valid : leaf_relativeHlawka330Band0Box0040_5.Valid model_relativeHlawka330Band0Box0040 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0040) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 0 false false).bisect 1 false true) leaf_relativeHlawka330Band0Box0040_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0040_6_valid : leaf_relativeHlawka330Band0Box0040_6.Valid model_relativeHlawka330Band0Box0040 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0040) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false) leaf_relativeHlawka330Band0Box0040_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0040_7_valid : leaf_relativeHlawka330Band0Box0040_7.Valid model_relativeHlawka330Band0Box0040 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0040) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band0Box0040_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0040_8_valid : leaf_relativeHlawka330Band0Box0040_8.Valid model_relativeHlawka330Band0Box0040 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0040) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band0Box0040_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0040_9_valid : leaf_relativeHlawka330Band0Box0040_9.Valid model_relativeHlawka330Band0Box0040 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0040) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band0Box0040_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0040_10_valid : leaf_relativeHlawka330Band0Box0040_10.Valid model_relativeHlawka330Band0Box0040 (((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0040) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 false false) leaf_relativeHlawka330Band0Box0040_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0040_11_valid : leaf_relativeHlawka330Band0Box0040_11.Valid model_relativeHlawka330Band0Box0040 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0040) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 false true).bisect 2 true false) leaf_relativeHlawka330Band0Box0040_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0040_12_valid : leaf_relativeHlawka330Band0Box0040_12.Valid model_relativeHlawka330Band0Box0040 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0040) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka330Band0Box0040_12 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0040 : tree_relativeHlawka330Band0Box0040.Valid model_relativeHlawka330Band0Box0040 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0040_0_valid,leaf_relativeHlawka330Band0Box0040_1_valid⟩,⟨leaf_relativeHlawka330Band0Box0040_2_valid,leaf_relativeHlawka330Band0Box0040_3_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band0Box0040_4_valid,leaf_relativeHlawka330Band0Box0040_5_valid⟩,⟨leaf_relativeHlawka330Band0Box0040_6_valid,⟨leaf_relativeHlawka330Band0Box0040_7_valid,leaf_relativeHlawka330Band0Box0040_8_valid⟩⟩⟩⟩,leaf_relativeHlawka330Band0Box0040_9_valid⟩,⟨leaf_relativeHlawka330Band0Box0040_10_valid,⟨leaf_relativeHlawka330Band0Box0040_11_valid,leaf_relativeHlawka330Band0Box0040_12_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0040 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(529/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,2,1],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0040.orders model_relativeHlawka330Band0Box0040.signs := by
    simpa only [model_relativeHlawka330Band0Box0040,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0040.orders model_relativeHlawka330Band0Box0040.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0040.orders model_relativeHlawka330Band0Box0040.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0040.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0040_0_valid
    · exact cap_relativeHlawka330Band0Box0040_1_valid
    · exact cap_relativeHlawka330Band0Box0040_2_valid
    · exact cap_relativeHlawka330Band0Box0040_3_valid
    · exact cap_relativeHlawka330Band0Box0040_4_valid
    · exact cap_relativeHlawka330Band0Box0040_5_valid
    · exact cap_relativeHlawka330Band0Box0040_6_valid
    · exact cap_relativeHlawka330Band0Box0040_7_valid
    · exact cap_relativeHlawka330Band0Box0040_8_valid
  have hExtra : model_relativeHlawka330Band0Box0040.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0040.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0040,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0040.signs i (model_relativeHlawka330Band0Box0040.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0040 p (33/10 : ℝ) (529/160:ℚ) (529/369:ℚ) supportGridRelative529d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative529d160n64,support_relativeHlawka330Band0Box0040,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0040 valid_relativeHlawka330Band0Box0040
private def model_relativeHlawka330Band0Box0041 : ChartReplay 64 77 9 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative529d160n64 (by decide) (529/369:ℚ) 14814185901842686212318405308820681609321675349921113765577903474786561458732678557175710168652750302979327474640360681278863541144168083101051973068646886659392152457916656045987526236088911705834923820822892986488233147461712235774408237322169532007443237537645412217726827953476141931304678541221974450818712170352358906243180276403303878631409045429124141748063819274254734882224177943655425629305461858474864123476086380530485184334453828869764156655649544249882571331747625540632791595136887270900947777395516820485585793418920555616910184641375852910506813421983731552701450383733942523772740636645402324754186448731390615876728446681224994701589338288076987275285593149675575619956960818884189538817015986793674547714191760347022112578181313354516852281350726149760660086016082791529064893844654326604953443320546474721850412851825872868472301568347996555867903360146426698320734426768817118148962058143193335758772749078485309030106908563137992586890040420458304051222494133244251432410507067075464300122925078442630935181949911232707035769129319179157911715386559926840407584066306215419580336232089833845794051511394885274586438904676409788834302269389357157952735855505581915394667421209882937371865508781915443505163455378136689516148433231495775313704077813241942961078694781426823427577849532903107914686256106542894444529263485372753179010770385285551000084016599885337747178577546062852017451270906818595520117870920695326608567582866014143167120932740133696860171558902582748904620270783646965692457254688214781981097775599447599145260599180738334099776127026565396830738326216608623715094418108263305878314028087057625353345290251453579436749352271170476382034441983488042872241592105499498837322493831943681663194060207364180713334523595537059433903544466950347958631940600662651031281534772165960255044142233472808219360848482499218862868342993847905125148640357504272702835494107066579801635634026178003642724436147021445248557619536559675313867969613374539463821590203064 j.val
  caps := ![cap_relativeHlawka330Band0Box0040_1,cap_relativeHlawka330Band0Box0040_7,cap_relativeHlawka330Band0Box0040_2,cap_relativeHlawka330Band0Box0040_0,cap_relativeHlawka330Band0Box0040_6,cap_relativeHlawka330Band0Box0040_5,cap_relativeHlawka330Band0Box0040_3,cap_relativeHlawka330Band0Box0040_4,cap_relativeHlawka330Band0Box0040_8]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0041_0 : ReplayLeaf 77 9 := (decodeReplayLeaf 16 3640843272569053648176203633693478409081927878982389252010000334888597704911626291596541875718001333507754523207272521979004538758459937153200091382772069372934777735460811663696872232895725460030531380444868329097105267992397137781986617328828672 (-2096701870161781423/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0041_1 : ReplayLeaf 77 9 := (decodeReplayLeaf 16 3639909672407656663430470672305309827466233733831677466222116856027895854514188943865687366203976026865767245287258594944065709778510811496442883693170377497415171290607119267458636208577647049070660997872077825370709670126665001799820673502290048 (-262020529931895277/62500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0041_2 : ReplayLeaf 77 9 := (decodeReplayLeaf 16 3639259150296480387340829384319700969696669406246734037467864283286732897836341269377057366795427881113794743468413104635132730167574488856514878249626606637500964629213817632479601495781149132685061664069777138770129103748105207291656401471045891 (-419157923373105697/100000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0041_3 : ReplayLeaf 77 9 := (decodeReplayLeaf 16 3634046091403468223176666765377088648784629003299730723629233700172752623416960076513088204994338765579456213096889482303681418050001754524922191247310276969675778815768662804639288018003961782722165085756068015607627870720009549085740051644776578 (-2092787529029901/500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0041_4 : ReplayLeaf 77 9 := (decodeReplayLeaf 16 3641939535816909973022407095745498278099911667947550606480652711971673907306397804523162322939807141692550501949183721469436529345733272278984619023930414322324390586558440548741057801412205405100220453117839785038304739484428761445611478903324933 (-1048666588984562183/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0041_5 : ReplayLeaf 77 9 := (decodeReplayLeaf 16 3642025646972046498893635012018077127089812848760820188298875005438599754869767017164129408371877384922215942271563054258188468342019044671124365983765920408141984218908465382511406099198415332315241678065643345776870412800722115420321984920322307 (-2097382818419936049/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0041_6 : ReplayLeaf 77 9 := (decodeReplayLeaf 16 3640503933147055790406399029402407038355308660059043779731984270105409101838381441008182399242650631625215316065070510522116087363923446166367012159868608540190105553298665925582350518798808114937286047654673572823036084120413654352122507115528451 (-419301297877072773/100000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0041_7 : ReplayLeaf 77 9 := (decodeReplayLeaf 16 3641045683272795635578122584511439911222895899197099004699300527529721270682325538556961004615295320947396179743220152441204205884885739029264239139759364863109844579042407349582532853536983262891697690377647131480499303838592315646060741150277891 (-419363687938420947/100000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0041_8 : ReplayLeaf 77 9 := (decodeReplayLeaf 16 3639773759519723770210688721082593292534444309901735038719753208980578093386781898928540435203560799740766281019826723675418331110425634776127959231125345051795932955114671362603961207556678284787572124368271751605391165492233255219376322175467779 (-131005373087674737/31250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0041_9 : ReplayLeaf 77 9 := (decodeReplayLeaf 16 3641534688362494537995429764531030178129817949825600937723567232742059377612864952956162865934498642141066275468139488640131074395511476861402988611560315281625428669145830566400902260732250871551988274106878026314631717832334878036850735999107202 (-1048550046327848651/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0041_10 : ReplayLeaf 77 9 := (decodeReplayLeaf 16 3641290133723782380295535947091992787996961155287790089139389004852370366272017001953087350584855713574604470362257325259057266997441965163229391917110367899155797941014067154752912041527273206264456114112900219931550770026370632737427372063752448 (-524239820543137381/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0041_11 : ReplayLeaf 77 9 := (decodeReplayLeaf 16 3639920507931109940290971517656054258365663455272982930812670146634337898400584834353220545789507244660906498788951967028441180471284622543712219110718814788016427209360732964583857061820050476869684477831305468457936630357133231749011235271508096 (-1048085259004194747/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0041_12 : ReplayLeaf 77 9 := (decodeReplayLeaf 16 3641830555456022203571133061616325952382277467362176245910035184467981463870726323596935233589856456670917707879176174433732886828824048441295526899363225824298386940192027487264234948230716743149218342248370471045852750530048044620918688231620867 (-209727044789892301/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0041_13 : ReplayLeaf 77 9 := (decodeReplayLeaf 16 3641460923452831147648881986229133139966353798399176894351441513892956380526830177704808274204832470585511341892135428554872857001092507214507842169894389952654600495289271570887577590504979927984426846671447918497467408006652206333177588190244994 (-104852879855259/25000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0041 : ChartTree 77 9 :=
  .split 2 false
    (.split 1 true
      (.split 0 true
        (.split 1 false
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band0Box0041_0)
            (.leaf leaf_relativeHlawka330Band0Box0041_1))
          (.leaf leaf_relativeHlawka330Band0Box0041_2))
        (.leaf leaf_relativeHlawka330Band0Box0041_3))
      (.leaf leaf_relativeHlawka330Band0Box0041_4))
    (.split 1 false
      (.split 0 true
        (.split 2 true
          (.split 1 true
            (.leaf leaf_relativeHlawka330Band0Box0041_5)
            (.leaf leaf_relativeHlawka330Band0Box0041_6))
          (.split 1 true
            (.leaf leaf_relativeHlawka330Band0Box0041_7)
            (.leaf leaf_relativeHlawka330Band0Box0041_8)))
        (.leaf leaf_relativeHlawka330Band0Box0041_9))
      (.split 0 true
        (.split 2 true
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band0Box0041_10)
            (.leaf leaf_relativeHlawka330Band0Box0041_11))
          (.leaf leaf_relativeHlawka330Band0Box0041_12))
        (.leaf leaf_relativeHlawka330Band0Box0041_13)))

private def supportIndex_relativeHlawka330Band0Box0041 {n : ℕ} (start : ℕ) (h : start+n≤77)
    (j : Fin n) : Fin 77 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box0041_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0041.support (supportIndex_relativeHlawka330Band0Box0041 0 (by decide) j)).witness).Valid supportGridRelative529d160n64 (529/369:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0041_through77 : ∀ j : Fin 13, ((model_relativeHlawka330Band0Box0041.support (supportIndex_relativeHlawka330Band0Box0041 64 (by decide) j)).witness).Valid supportGridRelative529d160n64 (529/369:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0041 : ∀ j, ((model_relativeHlawka330Band0Box0041.support j).witness).Valid supportGridRelative529d160n64 (529/369:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0041 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0041_through64 a
    rwa [hEq] at hValid
  by_cases ht77 : j.val<77
  · let a : Fin 13 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0041 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0041_through77 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box0041_0_valid : leaf_relativeHlawka330Band0Box0041_0.Valid model_relativeHlawka330Band0Box0041 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0041) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band0Box0041_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0041_1_valid : leaf_relativeHlawka330Band0Box0041_1.Valid model_relativeHlawka330Band0Box0041 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0041) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band0Box0041_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0041_2_valid : leaf_relativeHlawka330Band0Box0041_2.Valid model_relativeHlawka330Band0Box0041 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0041) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band0Box0041_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0041_3_valid : leaf_relativeHlawka330Band0Box0041_3.Valid model_relativeHlawka330Band0Box0041 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0041) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka330Band0Box0041_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0041_4_valid : leaf_relativeHlawka330Band0Box0041_4.Valid model_relativeHlawka330Band0Box0041 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0041) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band0Box0041_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0041_5_valid : leaf_relativeHlawka330Band0Box0041_5.Valid model_relativeHlawka330Band0Box0041 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0041) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false) leaf_relativeHlawka330Band0Box0041_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0041_6_valid : leaf_relativeHlawka330Band0Box0041_6.Valid model_relativeHlawka330Band0Box0041 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0041) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka330Band0Box0041_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0041_7_valid : leaf_relativeHlawka330Band0Box0041_7.Valid model_relativeHlawka330Band0Box0041 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0041) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 1 true false) leaf_relativeHlawka330Band0Box0041_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0041_8_valid : leaf_relativeHlawka330Band0Box0041_8.Valid model_relativeHlawka330Band0Box0041 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0041) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 1 true true) leaf_relativeHlawka330Band0Box0041_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0041_9_valid : leaf_relativeHlawka330Band0Box0041_9.Valid model_relativeHlawka330Band0Box0041 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0041) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka330Band0Box0041_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0041_10_valid : leaf_relativeHlawka330Band0Box0041_10.Valid model_relativeHlawka330Band0Box0041 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0041) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 0 false false) leaf_relativeHlawka330Band0Box0041_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0041_11_valid : leaf_relativeHlawka330Band0Box0041_11.Valid model_relativeHlawka330Band0Box0041 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0041) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka330Band0Box0041_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0041_12_valid : leaf_relativeHlawka330Band0Box0041_12.Valid model_relativeHlawka330Band0Box0041 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0041) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka330Band0Box0041_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0041_13_valid : leaf_relativeHlawka330Band0Box0041_13.Valid model_relativeHlawka330Band0Box0041 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0041) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka330Band0Box0041_13 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0041 : tree_relativeHlawka330Band0Box0041.Valid model_relativeHlawka330Band0Box0041 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0041_0_valid,leaf_relativeHlawka330Band0Box0041_1_valid⟩,leaf_relativeHlawka330Band0Box0041_2_valid⟩,leaf_relativeHlawka330Band0Box0041_3_valid⟩,leaf_relativeHlawka330Band0Box0041_4_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0041_5_valid,leaf_relativeHlawka330Band0Box0041_6_valid⟩,⟨leaf_relativeHlawka330Band0Box0041_7_valid,leaf_relativeHlawka330Band0Box0041_8_valid⟩⟩,leaf_relativeHlawka330Band0Box0041_9_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band0Box0041_10_valid,leaf_relativeHlawka330Band0Box0041_11_valid⟩,leaf_relativeHlawka330Band0Box0041_12_valid⟩,leaf_relativeHlawka330Band0Box0041_13_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0041 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(529/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,2,1],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0041.orders model_relativeHlawka330Band0Box0041.signs := by
    simpa only [model_relativeHlawka330Band0Box0041,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0041.orders model_relativeHlawka330Band0Box0041.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0041.orders model_relativeHlawka330Band0Box0041.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0041.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0040_1_valid
    · exact cap_relativeHlawka330Band0Box0040_7_valid
    · exact cap_relativeHlawka330Band0Box0040_2_valid
    · exact cap_relativeHlawka330Band0Box0040_0_valid
    · exact cap_relativeHlawka330Band0Box0040_6_valid
    · exact cap_relativeHlawka330Band0Box0040_5_valid
    · exact cap_relativeHlawka330Band0Box0040_3_valid
    · exact cap_relativeHlawka330Band0Box0040_4_valid
    · exact cap_relativeHlawka330Band0Box0040_8_valid
  have hExtra : model_relativeHlawka330Band0Box0041.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0041.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0041,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0041.signs i (model_relativeHlawka330Band0Box0041.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0041 p (33/10 : ℝ) (529/160:ℚ) (529/369:ℚ) supportGridRelative529d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative529d160n64,support_relativeHlawka330Band0Box0041,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0041 valid_relativeHlawka330Band0Box0041
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (33/10 : ℝ)≤p) (hb : p≤(529/160 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,0,2],![2,0,1]],![![0,2,1],![1,0,2],![2,1,0]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band0Box0040 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band0Box0041 p ha hb X h he ht

#print axioms solution
