-- Prove2me | solution 1 for Hlawka330.b3r0
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T02:43:16.356809+00:00
-- url     : https://prove2.me/submissions/c38f6eec-fe26-48f8-aea8-5d9a78988e2b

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

def gridExponentsRelative221d64n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10220642579248, 10220642579251), (10442673296075, 10442673296078), (10666079652284, 10666079652287),
  (10890849447657, 10890849447660), (11116970768564, 11116970768567), (11344431977157, 11344431977160), (11573221701126, 11573221701129),
  (11803328823977, 11803328823980), (12034742475790, 12034742475793), (12267452024442, 12267452024445), (12501447067248, 12501447067251),
  (12736717423009, 12736717423012), (12973253124438, 12973253124441), (13211044410934, 13211044410937), (13450081721700, 13450081721703),
  (13690355689161, 13690355689164), (13931857132694, 13931857132697), (14174577052623, 14174577052626), (14418506624487, 14418506624490),
  (14663637193550, 14663637193553), (14909960269555, 14909960269558), (15157467521691, 15157467521694), (15406150773774, 15406150773777),
  (15656001999633, 15656001999636), (15907013318675, 15907013318678), (16159176991639, 16159176991642), (16412485416512, 16412485416515),
  (16666931124611, 16666931124614), (16922506776820, 16922506776823), (17179205159964, 17179205159967), (17437019183335, 17437019183338),
  (17695941875339, 17695941875342), (17955966380272, 17955966380275), (18217085955216, 18217085955219), (18479293967053, 18479293967056),
  (18742583889577, 18742583889580), (19006949300723, 19006949300726), (19272383879884, 19272383879887), (19538881405329, 19538881405332),
  (19806435751711, 19806435751714), (20075040887654, 20075040887657), (20344690873435, 20344690873438), (20615379858734, 20615379858737),
  (20887102080464, 20887102080467), (21159851860674, 21159851860677), (21433623604522, 21433623604525), (21708411798307, 21708411798310),
  (21984211007577, 21984211007580), (22261015875287, 22261015875290), (22538821120022, 22538821120025), (22817621534271, 22817621534274),
  (23097411982763, 23097411982766), (23378187400844, 23378187400847), (23659942792916, 23659942792919), (23942673230909, 23942673230912),
  (24226373852814, 24226373852817), (24511039861253, 24511039861256), (24796666522088, 24796666522091), (25083249163077, 25083249163080),
  (25370783172567, 25370783172570), (25659263998228, 25659263998231), (25948687145816, 25948687145819), (26239048177977, 26239048177980),
  (26530342713088, 26530342713091)
]

def supportGridRelative221d64n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative221d64n64[i.val]!⟩

theorem supportGridValidRelative221d64n64 : supportGridRelative221d64n64.Valid (221/157:ℚ) (221/157:ℚ) := by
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
private def cap_relativeHlawka330Band3Box0000_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000001163/5000000000000:ℚ),(8881/5000000:ℚ),(8881/5000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0000_0_valid : cap_relativeHlawka330Band3Box0000_0.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0000_0) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0000_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4990121045981/5000000000000:ℚ),(44381/25000000:ℚ),(1758253/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0000_1_valid : cap_relativeHlawka330Band3Box0000_1.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0000_1) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0000_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000001163/5000000000000:ℚ),(8881/5000000:ℚ),(967937/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0000_2_valid : cap_relativeHlawka330Band3Box0000_2.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0000_2) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0000_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4990121045981/5000000000000:ℚ),(1758253/100000000:ℚ),(44381/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0000_3_valid : cap_relativeHlawka330Band3Box0000_3.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0000_3) (p:=(69/20:ℚ)) (caps:=![⟨(3830977041/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0000_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000001163/5000000000000:ℚ),(967937/100000000:ℚ),(8881/5000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0000_4_valid : cap_relativeHlawka330Band3Box0000_4.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0000_4) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0000_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4990121045981/5000000000000:ℚ),(1758253/100000000:ℚ),(967413/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0000_5_valid : cap_relativeHlawka330Band3Box0000_5.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0000_5) (p:=(69/20:ℚ)) (caps:=![⟨(3830977041/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0000_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(967937/100000000:ℚ),(967937/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0000_6_valid : cap_relativeHlawka330Band3Box0000_6.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0000_6) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0000_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4990121045981/5000000000000:ℚ),(967413/100000000:ℚ),(1758253/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0000_7_valid : cap_relativeHlawka330Band3Box0000_7.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0000_7) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0000 : ChartReplay 64 52 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative221d64n64 (by decide) (221/157:ℚ) 42519506612150829786095658624282684994335322264657383363900681677608361158042232843314382863965091658627725725925409162221212835769817688860187417702260666170686669634957241770668873015963737641717461222737405555688139936844426137678350351875238153573644465359442418512447652874819506565264593152032802681111342389916548615907033366655868927707866072286197371312667517141950129892190773083280170460452065816949830835403461114723670396589081984197299248369469835547647694260987428165837363646701050169830452601612490065089965938416937916655014393748722970159899394563779599944751597517816482896751062299316630391145485758309133581231877804205247134841991918575814783208774116660710010857809128979197635263623948979445717612454027918210877761750306951061105321712952486360987437364731363498509105295066248411242756033972951888525612866463437864708408468925216052015429601065124366123076374134092852016117982857637909719288971232302611545635391101669508283063977484845003802017146887880893015115403185004932065613945567715283675034704109797726160500433769879177721509473599631723026937053154701782438828809327653969578581251130376667977602051147621881966047128966965302990261292960171080518369602630843213869536865857329628441094513888551927170871979014762296449294493737073877124897666463698001470964888129120986619812810179831514942308679011237062 j.val
  caps := ![cap_relativeHlawka330Band3Box0000_0,cap_relativeHlawka330Band3Box0000_1,cap_relativeHlawka330Band3Box0000_2,cap_relativeHlawka330Band3Box0000_3,cap_relativeHlawka330Band3Box0000_4,cap_relativeHlawka330Band3Box0000_5,cap_relativeHlawka330Band3Box0000_6,cap_relativeHlawka330Band3Box0000_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (7/60:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0000_0 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 3930116350995885375835145363938929171863475629087452769078567676602494353846895022353622036322860963908413144272464361035144153745230356926655237241009126861005273402470637904742007684690582985566780906041614671644197335959795150371986208000540928 (-11316447542790717/2500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0000_1 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 3925086558312052812656300457736131163219390346305336598204704482400859748336664336637741947889070056661173337500830532432946919812832747483777306691528024817780777678213551776651332600528398156074962264557282463544533367108086033453436290854137984 (-1130196464252190921/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0000_2 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 3924868337120963605878157720157665119550679600709645450950360840959895835892295777321128186710724362255296477393891646166720844881243879601955011285996209294414250217656279746289025035356305362044274565029395051373136274232743955710153389803274496 (-282533407602855917/62500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0000_3 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 3929722026501747070271612185477231949093205767884223339151662513922793266194074857648149093066721470924942828945974443112058449760181510342844266715685242530532563674355337173529515109287971809755232034390164664652458374621171186743554462607810688 (-282882800219047299/62500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0000_4 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 3924810773402617177876263016061860680056444524884648462993787094333838842563379374857814627637198296116170532439851809084272272590744127452462174961338536741244751534925211313031669378569892709119833133470142448538932794671887560065253640454213760 (-282529273766036349/62500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0000_5 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 3928585182134803830119104011043459753594140896939682585804367152904436356944466050781962570586884150876197941685265928053520564998090196309909575249966177445785448230839822953608919698567733043813383687091132292988501177937077610231158820125507844 (-565601931098859327/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0000_6 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 3930156645598727673020032397686335683497165496331947127897825332007952672971908543714655447688177156872569605868032003590869865785204513984228183622761136701960330007641544522420945086755931676252087471522591993552655696988393800547118222589001988 (-1131656379653969121/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0000_7 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 3929980438107952788028712621086759610435625639081052354288119111344737858249253373694008458264298697466237563735469350995272279779600846116662200079367986060369090553534105967750257357261703850860752595596835100016600835659850228393848667261067394 (-565802801852272377/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0000_8 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 3923733316039217385765651214386409818596429272507106125876341583212671211223138500285191289372768456650923884410761775641760942799092337954423172935628782958357906493259994573907901299449882108834263484527198072444922661385174294590675336199950466 (-45192272334893109/10000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0000_9 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 3927622044753223618285906282508186332132404901346895662379378922087664288803071421377576956938902508735776682598350515957758561504087959927160416844168635489191375783104587511674931457016551171220483139931322155612652560518893877958146414867812482 (-1130926536893738761/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0000_10 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 3927991364193238403047241734952657688080886524755610943114570058405860562410224092012443084322182284556214862419381875828534565488253316084088262352902785518829166019628483960862191719289800953706989276437209465753304267906573893337538839397302402 (-2262065752975981953/500000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0000 : ChartTree 52 8 :=
  .split 0 true
    (.split 1 false
      (.split 2 false
        (.split 0 false
          (.split 1 true
            (.split 2 true
              (.leaf leaf_relativeHlawka330Band3Box0000_0)
              (.leaf leaf_relativeHlawka330Band3Box0000_1))
            (.leaf leaf_relativeHlawka330Band3Box0000_2))
          (.split 1 true
            (.leaf leaf_relativeHlawka330Band3Box0000_3)
            (.leaf leaf_relativeHlawka330Band3Box0000_4)))
        (.leaf leaf_relativeHlawka330Band3Box0000_5))
      (.leaf leaf_relativeHlawka330Band3Box0000_6))
    (.split 2 false
      (.split 1 false
        (.split 1 true
          (.leaf leaf_relativeHlawka330Band3Box0000_7)
          (.leaf leaf_relativeHlawka330Band3Box0000_8))
        (.leaf leaf_relativeHlawka330Band3Box0000_9))
      (.leaf leaf_relativeHlawka330Band3Box0000_10))

private theorem support_relativeHlawka330Band3Box0000 : ∀ j, ((model_relativeHlawka330Band3Box0000.support j).witness).Valid supportGridRelative221d64n64 (221/157:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka330Band3Box0000_0_valid : leaf_relativeHlawka330Band3Box0000_0.Valid model_relativeHlawka330Band3Box0000 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0000) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false) leaf_relativeHlawka330Band3Box0000_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0000_1_valid : leaf_relativeHlawka330Band3Box0000_1.Valid model_relativeHlawka330Band3Box0000 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0000) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band3Box0000_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0000_2_valid : leaf_relativeHlawka330Band3Box0000_2.Valid model_relativeHlawka330Band3Box0000 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0000) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka330Band3Box0000_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0000_3_valid : leaf_relativeHlawka330Band3Box0000_3.Valid model_relativeHlawka330Band3Box0000 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0000) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true false) leaf_relativeHlawka330Band3Box0000_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0000_4_valid : leaf_relativeHlawka330Band3Box0000_4.Valid model_relativeHlawka330Band3Box0000 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0000) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka330Band3Box0000_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0000_5_valid : leaf_relativeHlawka330Band3Box0000_5.Valid model_relativeHlawka330Band3Box0000 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0000) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band3Box0000_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0000_6_valid : leaf_relativeHlawka330Band3Box0000_6.Valid model_relativeHlawka330Band3Box0000 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0000) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band3Box0000_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0000_7_valid : leaf_relativeHlawka330Band3Box0000_7.Valid model_relativeHlawka330Band3Box0000 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 false false).bisect 1 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0000) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 false false).bisect 1 false false).bisect 1 true false) leaf_relativeHlawka330Band3Box0000_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0000_8_valid : leaf_relativeHlawka330Band3Box0000_8.Valid model_relativeHlawka330Band3Box0000 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 false false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0000) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 false false).bisect 1 false false).bisect 1 true true) leaf_relativeHlawka330Band3Box0000_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0000_9_valid : leaf_relativeHlawka330Band3Box0000_9.Valid model_relativeHlawka330Band3Box0000 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0000) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band3Box0000_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0000_10_valid : leaf_relativeHlawka330Band3Box0000_10.Valid model_relativeHlawka330Band3Box0000 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0000) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka330Band3Box0000_10 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0000 : tree_relativeHlawka330Band3Box0000.Valid model_relativeHlawka330Band3Box0000 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0000_0_valid,leaf_relativeHlawka330Band3Box0000_1_valid⟩,leaf_relativeHlawka330Band3Box0000_2_valid⟩,⟨leaf_relativeHlawka330Band3Box0000_3_valid,leaf_relativeHlawka330Band3Box0000_4_valid⟩⟩,leaf_relativeHlawka330Band3Box0000_5_valid⟩,leaf_relativeHlawka330Band3Box0000_6_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band3Box0000_7_valid,leaf_relativeHlawka330Band3Box0000_8_valid⟩,leaf_relativeHlawka330Band3Box0000_9_valid⟩,leaf_relativeHlawka330Band3Box0000_10_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0000 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(221/64 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0000.orders model_relativeHlawka330Band3Box0000.signs := by
    simpa only [model_relativeHlawka330Band3Box0000,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0000.orders model_relativeHlawka330Band3Box0000.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0000.orders model_relativeHlawka330Band3Box0000.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0000.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0000_0_valid
    · exact cap_relativeHlawka330Band3Box0000_1_valid
    · exact cap_relativeHlawka330Band3Box0000_2_valid
    · exact cap_relativeHlawka330Band3Box0000_3_valid
    · exact cap_relativeHlawka330Band3Box0000_4_valid
    · exact cap_relativeHlawka330Band3Box0000_5_valid
    · exact cap_relativeHlawka330Band3Box0000_6_valid
    · exact cap_relativeHlawka330Band3Box0000_7_valid
  have hExtra : model_relativeHlawka330Band3Box0000.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0000.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0000,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0000.signs i (model_relativeHlawka330Band3Box0000.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0000 p (69/20 : ℝ) (221/64:ℚ) (221/157:ℚ) supportGridRelative221d64n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative221d64n64,support_relativeHlawka330Band3Box0000,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0000 valid_relativeHlawka330Band3Box0000
private def model_relativeHlawka330Band3Box0001 : ChartReplay 64 90 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative221d64n64 (by decide) (221/157:ℚ) 25459769858326890646103525524368571806374540186772864968996124166608019805480222075601398910952729606448282285025933787737634444726410190779438032143279776126049057556013836396204372427782112638193598854938753487084096236624861215502415866690952968755468351615904414912151568297538926036061174852338586369621351048268485083715771586615088940047468410006390706646977044097084620595335929271680529053875139576335045235032459667367052478482658824706695095527012886565772020965907271101585155866854999447606923770040185027384827770667982907773346781235440435694389850120286239800040855217965259209812411512128748167102627297506884621938922668308031896531967604633727532305872828493363199495615768689387958953231798501639752667151943499867030301354409261184527966287278677877035424318230894283080231713887911959344444604440096733245737577319200113592234652593943105608695622596963260518178681916196396324388991284171642448032015998518643650354263765863875820722570297328556432801509513985025286771226195538953580296626262505920303253149263505718704024304982790780303006264439019020829376751060747968352111784410620505952245427370826980705141527000113292515416858089796576358779165044439887420156528586057245718995917338260258840875123424411471231652975629803343842847136500372189605394096794495466404334282615264063745327602273210519332970319352781352016055944956602856646359372086355707417814355482157816516127006960345760465477650157548235643413236739992644890777643823021895705059741230183567532713530378736402888535997244939380954625929415850698887798426755957049042646231643490380728271619493291602982019968183706490668717797424424065298735620733495793700561007705813696215878479468639664618379631086778544133760843772103824824601808459126674596209559592223864832787368979940615434315574336890975758304302272453210224455881603081943613622078979961170972181099414190489958638475504555801717815162994455807607149566651250024746365505749858927673095552730611200927212379987911675956560361827449632307624840904044511100160150008516997413181600227509398295234715810215536437271686581357296593947563221210710895645494815798638385781706889907786141085967673846199863955094903193610923434945905190202517592785789538464932251593339359112002070997122393944731810641350161373314889039071939510486805946756788957646474243268168110375989481678 j.val
  caps := ![cap_relativeHlawka330Band3Box0000_0,cap_relativeHlawka330Band3Box0000_1,cap_relativeHlawka330Band3Box0000_3,cap_relativeHlawka330Band3Box0000_4,cap_relativeHlawka330Band3Box0000_5,cap_relativeHlawka330Band3Box0000_6,cap_relativeHlawka330Band3Box0000_7,cap_relativeHlawka330Band3Box0000_2]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (7/60:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0001_0 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 3930511378757170753244879973157388431152600358303738843971914346524835132760158934636686919705823475151451367715699768968438252831334636470640711552606049839582838022825208654910113916568566225856222409406215002518978544288791878326843463756120320 (-1131758495560177083/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0001_1 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 3926535444916909504434986297232871739957065110976563380203357194451707582343969151902853099643901525758587140973570816189807057688616004121658198586315605461808799363156385677878047768962908132636892634961422175897720391721805131983883949084475648 (-565306838712967841/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0001_2 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 3929536207693293118227291509478927958276147157429263183817700130980913979812933434598368876074056537461531239048262403281120376814515108430620177799103223838216046706714513150234153049583760088192039309154824028384939503065207380146639467843649792 (-45259108122329841/10000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0001_3 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 3926336394267314988634753281409498716519020704433266917481921798570853043985963228598218488444192825868821755393218445156580958303485249222471993860048719497948665921721501173224733135498525714513610491145670062507228659482830167438633930211688704 (-45222253310055171/10000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0001_4 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 3929750756267057570177235265571941060127988198941524073497389317035258225016179097010143033202207200363242615275562689924834917317132521703840418261058135817306826457897110809496173141434008109776712256372148628342453067020029769626220580569649280 (-565769740092712189/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0001_5 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 3929144982783989731092695895873569695521550780308563524846868668652232446054364601953703737763015776113417931222815199526300548461779609758141124812622342859559451365493340375185376923189924081330269523325392326281974895356930241780797364928905344 (-11313650563025871/2500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0001_6 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 3928075183218413969455169015973330108537158930466372995291997186533988833552100270686411003527427236008975027549923221906277911163424128357756567569413630198227166896986980912485283560457508780419581794384756043256541542234496434886794219533336834 (-282764255825846483/62500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0001_7 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 3929819181555788441777795803047905425461783255723476559802062455194342389891909377243773083891260725279553441502829167132726227353462089918942393635661944568713809859651062123836692387978544666292825984257284342737769369449859687970309121854374144 (-565779588789955741/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0001_8 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 3929861351537690979678443166436057466122043915942697403118844063574094651088581888596984396351204647925441758963085376640293437470082614904231360367196076969380931812236454665025841871375880682491180466272234167285697839120454016287280373638856962 (-22631426228524659/5000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0001_9 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 3928988805383444396223808688009939851325593464161132018881564881803943615074339570973224091562572766912820329519215249499670763389731562854865986449028373228733353686195190426563779263175037225784027704895750463215123616482155659205500199901298947 (-2262640159565073/500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0001_10 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 3930365463847588757197570137962645765705054129403711693469553553592330304955989401336810854088013533293293287457387407611330664323578846123530118905122947788897932588449183999727210849821559381680219168027698990254020373087046776746904086352621698 (-141464559099390141/31250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0001_11 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 3929532144371998683737135000836656208127767041198839969148460488291830133853979907696722055056854239917616498040202833576416002256559869287691785404707870606712254137028180017727403371860704361376163649991499084340492024757263356584965813312741506 (-35358641615734427/7812500000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0001_12 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 3928059581106518927924619946551112464422809461132403705467995101840932517737433368362893250614928501001063165213739394557864334995740089462673567757212522066018244410100228124844279971339565415171388341924050142327772237067551077173877294667722882 (-1131052527607361007/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0001_13 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 3929158917892276437740896170757530293770348061846085471626918151058900150583923601293940766265305395309800122867605202318039365884021385573527663471137222442370212697567233236950384461960834026918144494837829510887259877816867534279368360155312258 (-90509525115555759/20000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0001 : ChartTree 90 8 :=
  .split 0 true
    (.split 2 true
      (.split 1 false
        (.split 0 false
          (.split 2 false
            (.split 1 true
              (.leaf leaf_relativeHlawka330Band3Box0001_0)
              (.leaf leaf_relativeHlawka330Band3Box0001_1))
            (.split 1 true
              (.leaf leaf_relativeHlawka330Band3Box0001_2)
              (.leaf leaf_relativeHlawka330Band3Box0001_3)))
          (.split 1 true
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band3Box0001_4)
              (.leaf leaf_relativeHlawka330Band3Box0001_5))
            (.leaf leaf_relativeHlawka330Band3Box0001_6)))
        (.split 0 false
          (.leaf leaf_relativeHlawka330Band3Box0001_7)
          (.leaf leaf_relativeHlawka330Band3Box0001_8)))
      (.leaf leaf_relativeHlawka330Band3Box0001_9))
    (.split 2 true
      (.split 1 false
        (.split 2 false
          (.leaf leaf_relativeHlawka330Band3Box0001_10)
          (.leaf leaf_relativeHlawka330Band3Box0001_11))
        (.leaf leaf_relativeHlawka330Band3Box0001_12))
      (.leaf leaf_relativeHlawka330Band3Box0001_13))

private def supportIndex_relativeHlawka330Band3Box0001 {n : ℕ} (start : ℕ) (h : start+n≤90)
    (j : Fin n) : Fin 90 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0001_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0001.support (supportIndex_relativeHlawka330Band3Box0001 0 (by decide) j)).witness).Valid supportGridRelative221d64n64 (221/157:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0001_through90 : ∀ j : Fin 26, ((model_relativeHlawka330Band3Box0001.support (supportIndex_relativeHlawka330Band3Box0001 64 (by decide) j)).witness).Valid supportGridRelative221d64n64 (221/157:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0001 : ∀ j, ((model_relativeHlawka330Band3Box0001.support j).witness).Valid supportGridRelative221d64n64 (221/157:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0001 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0001_through64 a
    rwa [hEq] at hValid
  by_cases ht90 : j.val<90
  · let a : Fin 26 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0001 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0001_through90 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0001_0_valid : leaf_relativeHlawka330Band3Box0001_0.Valid model_relativeHlawka330Band3Box0001 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0001) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false) leaf_relativeHlawka330Band3Box0001_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0001_1_valid : leaf_relativeHlawka330Band3Box0001_1.Valid model_relativeHlawka330Band3Box0001 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0001) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band3Box0001_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0001_2_valid : leaf_relativeHlawka330Band3Box0001_2.Valid model_relativeHlawka330Band3Box0001 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0001) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false) leaf_relativeHlawka330Band3Box0001_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0001_3_valid : leaf_relativeHlawka330Band3Box0001_3.Valid model_relativeHlawka330Band3Box0001 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0001) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true) leaf_relativeHlawka330Band3Box0001_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0001_4_valid : leaf_relativeHlawka330Band3Box0001_4.Valid model_relativeHlawka330Band3Box0001 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0001) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka330Band3Box0001_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0001_5_valid : leaf_relativeHlawka330Band3Box0001_5.Valid model_relativeHlawka330Band3Box0001 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0001) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band3Box0001_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0001_6_valid : leaf_relativeHlawka330Band3Box0001_6.Valid model_relativeHlawka330Band3Box0001 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0001) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka330Band3Box0001_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0001_7_valid : leaf_relativeHlawka330Band3Box0001_7.Valid model_relativeHlawka330Band3Box0001 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0001) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band3Box0001_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0001_8_valid : leaf_relativeHlawka330Band3Box0001_8.Valid model_relativeHlawka330Band3Box0001 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0001) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band3Box0001_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0001_9_valid : leaf_relativeHlawka330Band3Box0001_9.Valid model_relativeHlawka330Band3Box0001 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0001) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka330Band3Box0001_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0001_10_valid : leaf_relativeHlawka330Band3Box0001_10.Valid model_relativeHlawka330Band3Box0001 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0001) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band3Box0001_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0001_11_valid : leaf_relativeHlawka330Band3Box0001_11.Valid model_relativeHlawka330Band3Box0001 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0001) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band3Box0001_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0001_12_valid : leaf_relativeHlawka330Band3Box0001_12.Valid model_relativeHlawka330Band3Box0001 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0001) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band3Box0001_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0001_13_valid : leaf_relativeHlawka330Band3Box0001_13.Valid model_relativeHlawka330Band3Box0001 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0001) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka330Band3Box0001_13 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0001 : tree_relativeHlawka330Band3Box0001.Valid model_relativeHlawka330Band3Box0001 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0001_0_valid,leaf_relativeHlawka330Band3Box0001_1_valid⟩,⟨leaf_relativeHlawka330Band3Box0001_2_valid,leaf_relativeHlawka330Band3Box0001_3_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band3Box0001_4_valid,leaf_relativeHlawka330Band3Box0001_5_valid⟩,leaf_relativeHlawka330Band3Box0001_6_valid⟩⟩,⟨leaf_relativeHlawka330Band3Box0001_7_valid,leaf_relativeHlawka330Band3Box0001_8_valid⟩⟩,leaf_relativeHlawka330Band3Box0001_9_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band3Box0001_10_valid,leaf_relativeHlawka330Band3Box0001_11_valid⟩,leaf_relativeHlawka330Band3Box0001_12_valid⟩,leaf_relativeHlawka330Band3Box0001_13_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0001 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(221/64 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0001.orders model_relativeHlawka330Band3Box0001.signs := by
    simpa only [model_relativeHlawka330Band3Box0001,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0001.orders model_relativeHlawka330Band3Box0001.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0001.orders model_relativeHlawka330Band3Box0001.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0001.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0000_0_valid
    · exact cap_relativeHlawka330Band3Box0000_1_valid
    · exact cap_relativeHlawka330Band3Box0000_3_valid
    · exact cap_relativeHlawka330Band3Box0000_4_valid
    · exact cap_relativeHlawka330Band3Box0000_5_valid
    · exact cap_relativeHlawka330Band3Box0000_6_valid
    · exact cap_relativeHlawka330Band3Box0000_7_valid
    · exact cap_relativeHlawka330Band3Box0000_2_valid
  have hExtra : model_relativeHlawka330Band3Box0001.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0001.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0001,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0001.signs i (model_relativeHlawka330Band3Box0001.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0001 p (69/20 : ℝ) (221/64:ℚ) (221/157:ℚ) supportGridRelative221d64n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative221d64n64,support_relativeHlawka330Band3Box0001,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0001 valid_relativeHlawka330Band3Box0001
private def model_relativeHlawka330Band3Box0002 : ChartReplay 64 65 8 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative221d64n64 (by decide) (221/157:ℚ) 163834896333908566327520593888703385011492591848829495571963652130876765426723923073243317091950946071934807242511451915238139180281196115626147759176038708885890291052813289631803921445625860163847331652826206291582073606713034047513116563987136627623337008521848575999755144492329177325956391500357605223869256678251800972566955280797199631193205199943388028187489677530481270584686724746797154525292541996709870378024587124751109706095776890996935814245221175273640478169091085759531986866782174807163846725210273950397792528271517109608204684755609962499070189938205522379424446370618496245486883983536954321951828072383826646670176920420020624718157538792515177328544904575517027871253011462431004897729255062357964518734843640366738385254537449872732177948960329393363623594995915100507156377931787552475725370872276899773903739927056344498124504503600629347287490554762040801738182989168064284294141165218846598684289934315874677013694166126251828912444190787360082921636119984366477254469727355011308149060618138879850894165909123359424640274280841472851006497421986013858322292682646323556895980146973657886811395557607277708619884541346623590953105838249352967932286675048738518105486937655642914079583106038840313477804888526861714067459876843485358371727088610472990520332070904026806341117169104862045842343792014883137137024852801619906631668343038167430072244116925500749719188773129029194192399852243003596106540469358159383993625010415318696880667957454392166283609966981107134322668460554810479225520587337785121472301654431649782921687451707578580684784102229677396414506452846534531445920793712660012286966372248603998222538374294934349879582391870749539588408917 j.val
  caps := ![cap_relativeHlawka330Band3Box0000_0,cap_relativeHlawka330Band3Box0000_1,cap_relativeHlawka330Band3Box0000_3,cap_relativeHlawka330Band3Box0000_2,cap_relativeHlawka330Band3Box0000_4,cap_relativeHlawka330Band3Box0000_5,cap_relativeHlawka330Band3Box0000_6,cap_relativeHlawka330Band3Box0000_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (7/60:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0002_0 : ReplayLeaf 65 8 := (decodeReplayLeaf 16 3930463634731954116644165010953140112337913862170225416426442383077873322648173714888914331550930068104034865377490355344499449468952923221161638529914092207788550699894239677162065756243910892868029721270159233227899393662741079495684848589177088 (-4420877942749581/976562500000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0002_1 : ReplayLeaf 65 8 := (decodeReplayLeaf 16 3925370339629420283625640342387291030594449326945501439749937769207341779098432143328591789907741193149151450798711233942641187905277717444996269571603494424463499517204997669349647223496321896966781868027211488440846402278864434493455414842065152 (-565139089247928657/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0002_2 : ReplayLeaf 65 8 := (decodeReplayLeaf 16 3930407008703137514640611816763344325225323486041133336723544086945688439809809509793838334839054686596631459516095445982195309560912019621969814369153091401020530924632143149127693265750447329657041287246706906629640377617299950904902951975747840 (-1131728454566463989/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0002_3 : ReplayLeaf 65 8 := (decodeReplayLeaf 16 3930144846338813571923776307545514844748858897482857281689531508180251614836369907749836607590937973814104045815761479296232088461549944529043984986539997415402342747188272488435835216978875428838332269791807977408465858142498252291626035955888258 (-565826475243760677/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0002_4 : ReplayLeaf 65 8 := (decodeReplayLeaf 16 3930185323270175323864966386441402047630886261802154723496040744898334200223823618489664411456401561931121817190345313743097974218715957863028057291540037699094815972185759186360510418961448850805094255221310652201868001336433831963298228213874947 (-1131664599200620743/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0002_5 : ReplayLeaf 65 8 := (decodeReplayLeaf 16 3929985308884120234314303287531281127151372795512565466287748002159585079190853464780818343920215325436507075223425468277599491741636204473433815874511804802033501534256713868351864763020427846887317360789024356574476652538234964249496671791485056 (-565803503927500059/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0002_6 : ReplayLeaf 65 8 := (decodeReplayLeaf 16 3927211675349356587916940223013008770221413882390542950911371474544296234941430027368885624942751502412400051759654697754069814543624173345866623582662163650929147752193676781832704074408634203856915822936915997104266578909225480737267302236016768 (-22616167876560147/5000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0002_7 : ReplayLeaf 65 8 := (decodeReplayLeaf 16 3929920842728959217621460347837901160084308083107243900343703484506544592014568386896201479765905065931885618765317775504139569422410331197715698049478761768907158272991747744630043250154673893983230029247830144927173619109101372222689513989173376 (-1131588478094519161/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0002_8 : ReplayLeaf 65 8 := (decodeReplayLeaf 16 3930513931356445660339871240589392765362215262635716544774566988271441085092917298520579746459299544643193797395534753979535711747636024167064597612642316892452449805059118323759525687644141167009611111949882973139448407154052617065376827937738880 (-565879617121906709/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0002_9 : ReplayLeaf 65 8 := (decodeReplayLeaf 16 3929678033234649131778998299554077224564609391260785969992803251874100420900500995252342142016050504059159470321911779358158736873500434217674367644610105842341434925870083849487568830648868695981316214816419807023167508765307642711483012034298118 (-1131518529674229147/250000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0002 : ChartTree 65 8 :=
  .split 1 true
    (.split 0 false
      (.split 2 false
        (.split 0 true
          (.split 1 false
            (.split 2 true
              (.leaf leaf_relativeHlawka330Band3Box0002_0)
              (.leaf leaf_relativeHlawka330Band3Box0002_1))
            (.leaf leaf_relativeHlawka330Band3Box0002_2))
          (.leaf leaf_relativeHlawka330Band3Box0002_3))
        (.leaf leaf_relativeHlawka330Band3Box0002_4))
      (.split 2 false
        (.split 1 false
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band3Box0002_5)
            (.leaf leaf_relativeHlawka330Band3Box0002_6))
          (.leaf leaf_relativeHlawka330Band3Box0002_7))
        (.leaf leaf_relativeHlawka330Band3Box0002_8)))
    (.leaf leaf_relativeHlawka330Band3Box0002_9)

private def supportIndex_relativeHlawka330Band3Box0002 {n : ℕ} (start : ℕ) (h : start+n≤65)
    (j : Fin n) : Fin 65 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0002_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0002.support (supportIndex_relativeHlawka330Band3Box0002 0 (by decide) j)).witness).Valid supportGridRelative221d64n64 (221/157:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0002_through65 : ∀ j : Fin 1, ((model_relativeHlawka330Band3Box0002.support (supportIndex_relativeHlawka330Band3Box0002 64 (by decide) j)).witness).Valid supportGridRelative221d64n64 (221/157:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0002 : ∀ j, ((model_relativeHlawka330Band3Box0002.support j).witness).Valid supportGridRelative221d64n64 (221/157:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0002 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0002_through64 a
    rwa [hEq] at hValid
  by_cases ht65 : j.val<65
  · let a : Fin 1 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0002 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0002_through65 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0002_0_valid : leaf_relativeHlawka330Band3Box0002_0.Valid model_relativeHlawka330Band3Box0002 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0002) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false) leaf_relativeHlawka330Band3Box0002_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0002_1_valid : leaf_relativeHlawka330Band3Box0002_1.Valid model_relativeHlawka330Band3Box0002 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0002) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka330Band3Box0002_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0002_2_valid : leaf_relativeHlawka330Band3Box0002_2.Valid model_relativeHlawka330Band3Box0002 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0002) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band3Box0002_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0002_3_valid : leaf_relativeHlawka330Band3Box0002_3.Valid model_relativeHlawka330Band3Box0002 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0002) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band3Box0002_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0002_4_valid : leaf_relativeHlawka330Band3Box0002_4.Valid model_relativeHlawka330Band3Box0002 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0002) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka330Band3Box0002_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0002_5_valid : leaf_relativeHlawka330Band3Box0002_5.Valid model_relativeHlawka330Band3Box0002 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0002) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true false) leaf_relativeHlawka330Band3Box0002_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0002_6_valid : leaf_relativeHlawka330Band3Box0002_6.Valid model_relativeHlawka330Band3Box0002 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0002) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka330Band3Box0002_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0002_7_valid : leaf_relativeHlawka330Band3Box0002_7.Valid model_relativeHlawka330Band3Box0002 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0002) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band3Box0002_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0002_8_valid : leaf_relativeHlawka330Band3Box0002_8.Valid model_relativeHlawka330Band3Box0002 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0002) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false true) leaf_relativeHlawka330Band3Box0002_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0002_9_valid : leaf_relativeHlawka330Band3Box0002_9.Valid model_relativeHlawka330Band3Box0002 ((tailRatioRanges (1/4:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0002) (R:=(tailRatioRanges (1/4:ℚ)).bisect 1 true true) leaf_relativeHlawka330Band3Box0002_9 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0002 : tree_relativeHlawka330Band3Box0002.Valid model_relativeHlawka330Band3Box0002 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0002_0_valid,leaf_relativeHlawka330Band3Box0002_1_valid⟩,leaf_relativeHlawka330Band3Box0002_2_valid⟩,leaf_relativeHlawka330Band3Box0002_3_valid⟩,leaf_relativeHlawka330Band3Box0002_4_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band3Box0002_5_valid,leaf_relativeHlawka330Band3Box0002_6_valid⟩,leaf_relativeHlawka330Band3Box0002_7_valid⟩,leaf_relativeHlawka330Band3Box0002_8_valid⟩⟩,leaf_relativeHlawka330Band3Box0002_9_valid⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0002 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(221/64 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0002.orders model_relativeHlawka330Band3Box0002.signs := by
    simpa only [model_relativeHlawka330Band3Box0002,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0002.orders model_relativeHlawka330Band3Box0002.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0002.orders model_relativeHlawka330Band3Box0002.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0002.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0000_0_valid
    · exact cap_relativeHlawka330Band3Box0000_1_valid
    · exact cap_relativeHlawka330Band3Box0000_3_valid
    · exact cap_relativeHlawka330Band3Box0000_2_valid
    · exact cap_relativeHlawka330Band3Box0000_4_valid
    · exact cap_relativeHlawka330Band3Box0000_5_valid
    · exact cap_relativeHlawka330Band3Box0000_6_valid
    · exact cap_relativeHlawka330Band3Box0000_7_valid
  have hExtra : model_relativeHlawka330Band3Box0002.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0002.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0002,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0002.signs i (model_relativeHlawka330Band3Box0002.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0002 p (69/20 : ℝ) (221/64:ℚ) (221/157:ℚ) supportGridRelative221d64n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative221d64n64,support_relativeHlawka330Band3Box0002,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0002 valid_relativeHlawka330Band3Box0002
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (69/20 : ℝ)≤p) (hb : p≤(221/64 : ℝ)) (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,2,0],![2,0,1]]]
    let E : Fin 3 → Prop := ![((41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band3Box0000 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band3Box0001 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band3Box0002 p ha hb X h he ht

#print axioms solution
