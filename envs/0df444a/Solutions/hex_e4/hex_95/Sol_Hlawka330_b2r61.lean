-- Prove2me | solution 1 for Hlawka330.b2r61
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:32:00.68079+00:00
-- url     : https://prove2.me/submissions/b2635799-471b-4681-a8e9-0c28c751708a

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

def gridExponentsRelative551d160n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10220890394068, 10220890394071), (10443175832876, 10443175832879), (10666843789048, 10666843789051),
  (10891882033598, 10891882033601), (11118278624518, 11118278624521), (11346021895974, 11346021895977), (11575100448050, 11575100448053),
  (11805503137018, 11805503137021), (12037219066088, 12037219066091), (12270237576623, 12270237576626), (12504548239772, 12504548239775),
  (12740140848513, 12740140848516), (12977005410069, 12977005410072), (13215132138677, 13215132138680), (13454511448695, 13454511448698),
  (13695133948024, 13695133948027), (13936990431816, 13936990431819), (14180071876477, 14180071876480), (14424369433919, 14424369433922),
  (14669874426071, 14669874426074), (14916578339622, 14916578339625), (15164472820984, 15164472820987), (15413549671470, 15413549671473),
  (15663800842671, 15663800842674), (15915218432019, 15915218432022), (16167794678530, 16167794678533), (16421521958724, 16421521958727),
  (16676392782695, 16676392782698), (16932399790345, 16932399790348), (17189535747757, 17189535747760), (17447793543710, 17447793543713),
  (17707166186329, 17707166186332), (17967646799848, 17967646799851), (18229228621514, 18229228621517), (18491904998581, 18491904998584),
  (18755669385434, 18755669385437), (19020515340803, 19020515340806), (19286436525084, 19286436525087), (19553426697745, 19553426697748),
  (19821479714836, 19821479714839), (20090589526576, 20090589526579), (20360750175022, 20360750175025), (20631955791822, 20631955791825),
  (20904200596043, 20904200596046), (21177478892066, 21177478892069), (21451785067558, 21451785067561), (21727113591503, 21727113591506),
  (22003459012305, 22003459012308), (22280815955942, 22280815955945), (22559179124189, 22559179124192), (22838543292889, 22838543292892),
  (23118903310282, 23118903310285), (23400254095387, 23400254095390), (23682590636428, 23682590636431), (23965907989317, 23965907989320),
  (24250201276172, 24250201276175), (24535465683890, 24535465683893), (24821696462755, 24821696462758), (25108888925090, 25108888925093),
  (25397038443947, 25397038443950), (25686140451840, 25686140451843), (25976190439505, 25976190439508), (26267183954705, 26267183954708),
  (26559116601062, 26559116601065)
]

def supportGridRelative551d160n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative551d160n64[i.val]!⟩

theorem supportGridValidRelative551d160n64 : supportGridRelative551d160n64.Valid (551/391:ℚ) (551/391:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (55/16 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (55852736861/250000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1531609855869/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (305852736861/250000000000 : ℝ) ^ (55/16 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(305852736861/250000000000:ℚ)) (y:=(2:ℚ)) (p:=(55/16:ℚ)) ⟨305852736861, 250000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13765719330309/10000000000000 : ℝ) ^ (55/16 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13765719330309/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(55/16:ℚ)) ⟨13765719330309, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (55/16 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(2336333/1870000:ℚ),(397812093/187000000:ℚ),(361943/500000:ℚ),(55852736861/250000000000:ℚ),(1531609855869/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band2Box0610_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000001649/5000000000000:ℚ),(182959/100000000:ℚ),(988391/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0610_0_valid : cap_relativeHlawka330Band2Box0610_0.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0610_0) (p:=(55/16:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17039183323/2000000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(17039183323/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0610_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000001649/5000000000000:ℚ),(182959/100000000:ℚ),(182959/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0610_1_valid : cap_relativeHlawka330Band2Box0610_1.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0610_1) (p:=(55/16:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(1965930581/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0610_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9979864220203/10000000000000:ℚ),(896911/50000000:ℚ),(182857/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0610_2_valid : cap_relativeHlawka330Band2Box0610_2.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0610_2) (p:=(55/16:ℚ)) (caps:=![⟨(1965930581/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0610_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4989932109939/5000000000000:ℚ),(493921/50000000:ℚ),(896911/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0610_3_valid : cap_relativeHlawka330Band2Box0610_3.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0610_3) (p:=(55/16:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17039183323/2000000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(17039183323/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0610_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000001649/5000000000000:ℚ),(988391/100000000:ℚ),(182959/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0610_4_valid : cap_relativeHlawka330Band2Box0610_4.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0610_4) (p:=(55/16:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0610_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9959752032703/10000000000000:ℚ),(1792827/100000000:ℚ),(1792827/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0610_5_valid : cap_relativeHlawka330Band2Box0610_5.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0610_5) (p:=(55/16:ℚ)) (caps:=![⟨(1965930581/2500000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(17039183323/2000000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(17039183323/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0610_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4989932109939/5000000000000:ℚ),(896911/50000000:ℚ),(493921/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0610_6_valid : cap_relativeHlawka330Band2Box0610_6.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0610_6) (p:=(55/16:ℚ)) (caps:=![⟨(1965930581/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(17039183323/2000000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(17039183323/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0610_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(988391/100000000:ℚ),(988391/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0610_7_valid : cap_relativeHlawka330Band2Box0610_7.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0610_7) (p:=(55/16:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17039183323/2000000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(17039183323/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band2Box0610 : ChartReplay 64 80 8 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative551d160n64 (by decide) (551/391:ℚ) 7028222855048371881009457033914432790027741833891858033213356534131459408302320152011329163742998048527655781131216672131886889700605338110511996676344669126643354727366734678136892385742253583725866804095044881996150284182327719268559768796139763662427557216795270555466051518009829017591739788602662871138969895422310568673611507442448676199647390701839261082219496341758186791575014440926627177094511911632728159432234354372491563997853691416977825505404221651058883048266632419283391749202546103553853107777037838463911779514537705833979398690450884575344196037048719730348623472573947549513072732270227413417323806571777379252540231897454789463689310324228360360407848204013085306251194502163784096184202626409896522499650482453850925014506699687147783207918928644754673743010381656238411063025087376736577262400598577675826781380358535733152394989222430597910457006738466292543083136515679152108943142594077443952811400480724146913125431818475115595861783520584209531227588191427017495728947683975264673752500981513548478646503668744206621724576067582917606186993040217227330360445548373737846765049834756133670263229995585573112874450284775607577214726314535044999675772218730531612711012865594223549741267668890666274043056851320621597851658873928785041126493851793086401787644377189841913581395287142118158805917000847157082609898016703082723850055473822272706317217629399565808738669373342876389938614252074428090494709136736350189145597964885553570508896173334190476550076985687179297871631403737322799495391594957546374370190491351588918093841628807359349297715029934311478017158353973470016885616322172264326160586327071988964143671091764317985614551391204865168860016626963324621716930276961754650053141744232511081784353927657091840115697594220080561350814901510483405103687095998521042898666298097288427402259064979481865669017543930117159553997107349875797152484643754672107393052240621643237701035008777586076307951096552774976445434649620067228278252345915475576327235140478881952429198074456278022486625160725432245017064010417711921556005013015021663 j.val
  caps := ![cap_relativeHlawka330Band2Box0610_0,cap_relativeHlawka330Band2Box0610_1,cap_relativeHlawka330Band2Box0610_2,cap_relativeHlawka330Band2Box0610_3,cap_relativeHlawka330Band2Box0610_4,cap_relativeHlawka330Band2Box0610_5,cap_relativeHlawka330Band2Box0610_6,cap_relativeHlawka330Band2Box0610_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0610_0 : ReplayLeaf 80 8 := (decodeReplayLeaf 16 3902669188680406796559956336625251898587230163360395747603304541406831144366468409281019408347683323202709901806447232758956773275323094555550155695960335491651436627375553185516729873136860808550830905093223903053840227706098421906849520508514433 (-105069838042813531793799/23375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0610_1 : ReplayLeaf 80 8 := (decodeReplayLeaf 16 3902738004673107929863141400641550653022052613269245718062818074330079548054768546709119690420549735456668226711868107793027942902603804744201757981188873696409291787079405694504670237010821664646285431516480138904931687224589058901215636379586689 (-210143382737801921115483/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0610_2 : ReplayLeaf 80 8 := (decodeReplayLeaf 16 3902897932831772035336791850028222364381980884117038864998715445522555643689734744570319964200155517701504352070133449483370668005906188236414371467827524299979418707419603187881835237941534010068827090731171293864469631263244252194683495413686401 (-210151992307565418015483/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0610_3 : ReplayLeaf 80 8 := (decodeReplayLeaf 16 3902978548084388412482244624244856024159253166054513450733236980703221900451381005007208072835531198397745957123195187969786362107593300521889106382849849998714476673888845099247813176851058228988414190909414863969481255717120779613571958083588225 (-26269541510358612267921/5843750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0610_4 : ReplayLeaf 80 8 := (decodeReplayLeaf 16 3902842166351690961304056832853150137977930466596026537284757335034156593657162745203535196634683984581134789008833671282411284129867985666583355536872846821680721825133117736356367927117076951038129763479939357227351093053383861156223629550649473 (-105074494086873016230363/23375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0610_5 : ReplayLeaf 80 8 := (decodeReplayLeaf 16 3902703440395169344776975178405862134000648000072189983726305403963710328194329705402340255648528024087516126309926370206125956854755480162699788198827559950338970468610173732279618172224488522303453019737216044292829473698625120263053266025242755 (-210141517735088669494617/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0610_6 : ReplayLeaf 80 8 := (decodeReplayLeaf 16 3902901631496027661188807714574168560211176170297438011410017548682375628991745072459784657689352687417122824965431325479892713462504990982981993431929463341821641528270018514080918802147591978368687201064397041863069514911282342541697733421027459 (-105076096002544831877067/23375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0610_7 : ReplayLeaf 80 8 := (decodeReplayLeaf 16 3903365214780701224193475424746797289835118638936986025802981261671080610163830768633321947314555764713895608952584737270267403515366577839126900503683931583443211072588354956669418468608143751272191524607180731159925498211948539955363261267288325 (-210177153379042278427983/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0610_8 : ReplayLeaf 80 8 := (decodeReplayLeaf 16 3903766650087105495921241689713555436788246995716950593830762248581032114975358684475710222288237555147625774206007772766344579732334239494786771319045775988019453214903139979576069871598821856682479104307966843636838106575808110764219355270455557 (-52549691758453878976467/11687500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0610_9 : ReplayLeaf 80 8 := (decodeReplayLeaf 16 3903569370628845246762843461694772373883477996430305595984910293716534812040209408834180572707573154689234743618188643324870047089000277212814551575796957601925055397945908461551356780488000350843052300157520802400525949848292120181112088590524678 (-52547036142947511592863/11687500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0610_10 : ReplayLeaf 80 8 := (decodeReplayLeaf 16 3895754692135892907644438786953047311826756575961976024601869470928462689133244553879259072890471723085324679199578472092263590994380184217782971397710008248463462821995381081601229413375301234291373037102556060793422894654784816491677637506736391 (-5244184122105241678149/1168750000000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0610 : ChartTree 80 8 :=
  .split 2 true
    (.split 0 false
      (.split 1 true
        (.split 1 false
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band2Box0610_0)
            (.leaf leaf_relativeHlawka330Band2Box0610_1))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band2Box0610_2)
            (.leaf leaf_relativeHlawka330Band2Box0610_3)))
        (.leaf leaf_relativeHlawka330Band2Box0610_4))
      (.split 1 true
        (.split 0 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band2Box0610_5)
            (.leaf leaf_relativeHlawka330Band2Box0610_6))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band2Box0610_7)
            (.leaf leaf_relativeHlawka330Band2Box0610_8)))
        (.leaf leaf_relativeHlawka330Band2Box0610_9)))
    (.leaf leaf_relativeHlawka330Band2Box0610_10)

private def supportIndex_relativeHlawka330Band2Box0610 {n : ℕ} (start : ℕ) (h : start+n≤80)
    (j : Fin n) : Fin 80 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band2Box0610_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band2Box0610.support (supportIndex_relativeHlawka330Band2Box0610 0 (by decide) j)).witness).Valid supportGridRelative551d160n64 (551/391:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0610_through80 : ∀ j : Fin 16, ((model_relativeHlawka330Band2Box0610.support (supportIndex_relativeHlawka330Band2Box0610 64 (by decide) j)).witness).Valid supportGridRelative551d160n64 (551/391:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0610 : ∀ j, ((model_relativeHlawka330Band2Box0610.support j).witness).Valid supportGridRelative551d160n64 (551/391:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0610 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0610_through64 a
    rwa [hEq] at hValid
  by_cases ht80 : j.val<80
  · let a : Fin 16 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0610 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0610_through80 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band2Box0610_0_valid : leaf_relativeHlawka330Band2Box0610_0.Valid model_relativeHlawka330Band2Box0610 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0610) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band2Box0610_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0610_1_valid : leaf_relativeHlawka330Band2Box0610_1.Valid model_relativeHlawka330Band2Box0610 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0610) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band2Box0610_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0610_2_valid : leaf_relativeHlawka330Band2Box0610_2.Valid model_relativeHlawka330Band2Box0610 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0610) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band2Box0610_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0610_3_valid : leaf_relativeHlawka330Band2Box0610_3.Valid model_relativeHlawka330Band2Box0610 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0610) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band2Box0610_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0610_4_valid : leaf_relativeHlawka330Band2Box0610_4.Valid model_relativeHlawka330Band2Box0610 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0610) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka330Band2Box0610_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0610_5_valid : leaf_relativeHlawka330Band2Box0610_5.Valid model_relativeHlawka330Band2Box0610 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0610) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false false) leaf_relativeHlawka330Band2Box0610_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0610_6_valid : leaf_relativeHlawka330Band2Box0610_6.Valid model_relativeHlawka330Band2Box0610 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0610) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band2Box0610_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0610_7_valid : leaf_relativeHlawka330Band2Box0610_7.Valid model_relativeHlawka330Band2Box0610 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0610) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false false) leaf_relativeHlawka330Band2Box0610_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0610_8_valid : leaf_relativeHlawka330Band2Box0610_8.Valid model_relativeHlawka330Band2Box0610 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0610) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka330Band2Box0610_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0610_9_valid : leaf_relativeHlawka330Band2Box0610_9.Valid model_relativeHlawka330Band2Box0610 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0610) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka330Band2Box0610_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0610_10_valid : leaf_relativeHlawka330Band2Box0610_10.Valid model_relativeHlawka330Band2Box0610 ((tailRatioRanges (1/4:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0610) (R:=(tailRatioRanges (1/4:ℚ)).bisect 2 true true) leaf_relativeHlawka330Band2Box0610_10 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0610 : tree_relativeHlawka330Band2Box0610.Valid model_relativeHlawka330Band2Box0610 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0610_0_valid,leaf_relativeHlawka330Band2Box0610_1_valid⟩,⟨leaf_relativeHlawka330Band2Box0610_2_valid,leaf_relativeHlawka330Band2Box0610_3_valid⟩⟩,leaf_relativeHlawka330Band2Box0610_4_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band2Box0610_5_valid,leaf_relativeHlawka330Band2Box0610_6_valid⟩,⟨leaf_relativeHlawka330Band2Box0610_7_valid,leaf_relativeHlawka330Band2Box0610_8_valid⟩⟩,leaf_relativeHlawka330Band2Box0610_9_valid⟩⟩,leaf_relativeHlawka330Band2Box0610_10_valid⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0610 (p : ℝ) (hpa : (55/16 : ℝ)≤p) (hpb : p≤(551/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (2336333/1870000 : ℝ) (397812093/187000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0610.orders model_relativeHlawka330Band2Box0610.signs := by
    simpa only [model_relativeHlawka330Band2Box0610,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0610.orders model_relativeHlawka330Band2Box0610.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0610.orders model_relativeHlawka330Band2Box0610.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0610.caps j).Valid (55/16 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0610_0_valid
    · exact cap_relativeHlawka330Band2Box0610_1_valid
    · exact cap_relativeHlawka330Band2Box0610_2_valid
    · exact cap_relativeHlawka330Band2Box0610_3_valid
    · exact cap_relativeHlawka330Band2Box0610_4_valid
    · exact cap_relativeHlawka330Band2Box0610_5_valid
    · exact cap_relativeHlawka330Band2Box0610_6_valid
    · exact cap_relativeHlawka330Band2Box0610_7_valid
  have hExtra : model_relativeHlawka330Band2Box0610.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0610.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0610,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0610.signs i (model_relativeHlawka330Band2Box0610.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0610 p (55/16 : ℝ) (551/160:ℚ) (551/391:ℚ) supportGridRelative551d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative551d160n64,support_relativeHlawka330Band2Box0610,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0610 valid_relativeHlawka330Band2Box0610
private def cap_relativeHlawka330Band2Box0611_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(4989932107899/5000000000000:ℚ),(896911/50000000:ℚ),(6753/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0611_6_valid : cap_relativeHlawka330Band2Box0611_6.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0611_6) (p:=(55/16:ℚ)) (caps:=![⟨(1965930581/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(725834421/10000000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(725834421/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0611_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9978001707703/10000000000000:ℚ),(179373/10000000:ℚ),(6639/2000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0611_7_valid : cap_relativeHlawka330Band2Box0611_7.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0611_7) (p:=(55/16:ℚ)) (caps:=![⟨(1965930581/2500000000000:ℚ),(725834421/10000000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(725834421/10000000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0611_8 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9988443007703/10000000000000:ℚ),(1107519/100000000:ℚ),(182857/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0611_8_valid : cap_relativeHlawka330Band2Box0611_8.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0611_8) (p:=(55/16:ℚ)) (caps:=![⟨(1965930581/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(3169143267/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3169143267/1000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0611_9 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9986580058853/10000000000000:ℚ),(553731/50000000:ℚ),(6639/2000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0611_9_valid : cap_relativeHlawka330Band2Box0611_9.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0611_9) (p:=(55/16:ℚ)) (caps:=![⟨(1965930581/2500000000000:ℚ),(725834421/10000000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(3169143267/1000000000000:ℚ),(725834421/10000000000000:ℚ)⟩,⟨(3169143267/1000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0611_10 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9960848502981/10000000000000:ℚ),(1239999/50000000:ℚ),(331391/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0611_10_valid : cap_relativeHlawka330Band2Box0611_10.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0611_10) (p:=(55/16:ℚ)) (caps:=![⟨(3169143267/1000000000000:ℚ),(725834421/10000000000000:ℚ)⟩,⟨(3169143267/1000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(725834421/10000000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0611_11 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9962706646731/10000000000000:ℚ),(19841/800000:ℚ),(182549/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0611_11_valid : cap_relativeHlawka330Band2Box0611_11.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0611_11) (p:=(55/16:ℚ)) (caps:=![⟨(3169143267/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3169143267/1000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0611_14 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9979864220203/10000000000000:ℚ),(182857/100000000:ℚ),(896911/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0611_14_valid : cap_relativeHlawka330Band2Box0611_14.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0611_14) (p:=(55/16:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17039183323/2000000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(17039183323/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band2Box0611 : ChartReplay 64 177 15 where
  parameters := θ
  orders := ![![0,2,1],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative551d160n64 (by decide) (551/391:ℚ) 5285056662104288100841389275666346907885397821526759105144784274166848730750633317890996936265354438423192584708583968389064378425392979908328610551177374025229543829144238010184831328182585145735369525549262399073245541529833566463165222934272873944431343669184210803480636719676335868065278024612515903400236493570865124113647661999260520649859874734470159060261221890915459478659964210979461620579805591819011662499922000128810682192744333439230308542693131529473678600167643872775747974288170871092749707221829771000484298254319127002691346394113053309172969722796419622988324275116064398639225717294426845087696153377302083441791609216748698703967932473566805002053283247673377119824199449501097497812965803510734869787495009690223095179085132418040748939782951821744040498745515842347642877103110549430447716808436003175859078423994571953983116302831942103790612078370248607836237697315938333022284094668922319935634103694086171901594522794702137691348435867513254188724974603319979238798973247508874270620807424285247640885091128087924464194974034501154183045655849702159350073036379478051977205143583329791133017032616301042991926104774629202123874475837474976997903150936974802969488151435939153193471952126462875850458256080536566512598232605687998586737669302281653374173986990813950292475448453051542112385443899177694037446162579513881934274443451895212998074802159218118912145325888900855553030417706718593674995862683756065393519404772127100297506318702538816127375646912259598662698606314375927572117987839266038826294026916124241460430750473038739277242578141563595995430736479311617440543280974204143186825109600045489178422212820799433335921108402007313703830236282420668060917715931466845498387443272210505828967478625741112119171158361240591918245856962953122917174263865314411915578469545842561239889279388535204920278561355889501281390385170298435659517046690447250259614950039035877547142288615119753518677126299990215347520691743467207043975645771718291600947644784040491717490547364613350194582510436554009041609713595520712974612479582906020759571325940671725123922055915665929997913216563669546850862019312809262233299991774356584673456082405169384424654719138505498047246300983543317265055339750057749285618201099598168002541348882330550197661167974330069920565497756503824428975280123848076116369903842985688304598190656760177516741513209291660074887879525465558880926125663416758958486449685271855599150879567067351351140877011820243435153898544699230791413217197113541312112687695812168957743790697670168237572861582858037709129141287454356738344712394794382539844276301462579515138185216416425362318363653052797313669052018743018704968897725196758922184787745783075494577781772062976646765552746009441611120229849319894000672860761250421290722926628560742427852299103006216898813800915930073158520371902318554977097391253561402814297122267989646255254366375313038356469881540130826405750484414563509116072372618402850953403986713524000402847260542155021478618322022399299858882767837987024825569116499399456344100374592783539444569019070700489475862004169991323937959535336330610310280776715773483357240397927680568844256419635138210791185985152886412040493295511029511402745871162762260476466025709089026091026140275579591863194671079690686471465886319426737307310882538869714643219961499710443732512162208761439533875122758469536629584996100125864166261981629419605915903657774202783216345791410743716482173330123900036193526680511797845385597640475360388838263187151420463042846099321927042671542497454469746266848380844872450867187979542516245297392813711380426617346971657538823004861465052266373611322430879575299363690354750822568060742946407711661374444311680426146326831555739382885420786027040565901972354345181404140567740704609189292024789635614473197299177076027422976872092463498090743683717953762043258262669379307870022222372734641395353466020232478360702088493600536773323406225295835154947193226293638232320001020160895846530549423038620530863237124056151648595110083516173384453654217360547853978178474989207341416387999853623906228872283915680597895076989300980899496457805329149790997078149192481128865658531814775115799699101902576310460525143117036741589325556847714715763014047966159424304242823964113574103904562723594476846244705557512216570544765904808134308779813770136962455978093766086452095434691383059197344198863669735252917660363201646559548507271846588598554209253963514476910242080766103615323588443458721101380017512589028433989632263485382407794306524461588255175632501620993269615079587376473429970237331541031 j.val
  caps := ![cap_relativeHlawka330Band2Box0610_1,cap_relativeHlawka330Band2Box0610_0,cap_relativeHlawka330Band2Box0610_2,cap_relativeHlawka330Band2Box0610_3,cap_relativeHlawka330Band2Box0610_4,cap_relativeHlawka330Band2Box0610_7,cap_relativeHlawka330Band2Box0611_6,cap_relativeHlawka330Band2Box0611_7,cap_relativeHlawka330Band2Box0611_8,cap_relativeHlawka330Band2Box0611_9,cap_relativeHlawka330Band2Box0611_10,cap_relativeHlawka330Band2Box0611_11,cap_relativeHlawka330Band2Box0610_5,cap_relativeHlawka330Band2Box0610_6,cap_relativeHlawka330Band2Box0611_14]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0611_0 : ReplayLeaf 177 15 := (decodeReplayLeaf 16 3902951849979725348117116356283478412186195772290157005152881964514985509736827139328265710377169058499838054456302610280857406260599725216633606283696340985862735153979132147022501000448415573124607958336219711650192166850354864951708683498660096 (-105077448313132711756299/23375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0611_1 : ReplayLeaf 177 15 := (decodeReplayLeaf 16 3902591386496378780696048946454127961285840310670479010508433815619475744865946362754994029043787849434255977000855173848859424529234908300610460039759135819572998753693802334373812644970131615215633365050936557676539828502152439365513996617916544 (-210135488123418828315483/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0611_2 : ReplayLeaf 177 15 := (decodeReplayLeaf 16 3902977714582584403331624094597550222269620315905587032539457677212248978114098439292175907534379265151114028967857457271568939901532591964894113620399610449894407575110361643275854737508695265271871963931846823817476833051546287595959056393019648 (-210156298568544798540483/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0611_3 : ReplayLeaf 177 15 := (decodeReplayLeaf 16 3902684973120821630815059608178728932231235424853890134804611852047919472934351443105346801017821436772655318685966035676611408240315571532570656631689905657384111240579595675618444075005229889833407303730896727958816933651766627935914344906903680 (-26267566064861291161671/5843750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0611_4 : ReplayLeaf 177 15 := (decodeReplayLeaf 16 3893337328528522660700084277730298771982949121719492820384131085699615132448454688535596482142129185125137326077274089834275499243902679488117286324776124889365464628471173476375871491087141525854509602309454503115014249625607234324154217842856066 (-104818600296020483763729/23375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0611_5 : ReplayLeaf 177 15 := (decodeReplayLeaf 16 3902361444186170695505632217571249840814102332092288874825042431132447073712043117136612978806445500242547442744545240415704992320711828021793804163298858571866935704242414233811775429991765227938813301917791560314116058324618712319031737704751365 (-210123103492930356265983/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0611_6 : ReplayLeaf 177 15 := (decodeReplayLeaf 16 3903048119438100039715384412824550436043181465125755599086455852844288204040896074261445970318370670208236003475357100548025602995283299358124064563008056136446993204781701466164615223490280053896699218007835026089368104064315777649332236888547584 (-105080040370781902047933/23375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0611_7 : ReplayLeaf 177 15 := (decodeReplayLeaf 16 3903743989256806336696620250488271559874440936249865196806997120383669784895684108839201665410615385773296252786357449971991050983981393124246589124995997922610164991064509906263206044320429850899296882639754077812857754532712537480108743209754880 (-210197549177537693077983/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0611_8 : ReplayLeaf 177 15 := (decodeReplayLeaf 16 3903106829221426877905143821670525831296771846955690832727525009210181068608053133680631896342762419849549139390524802359708237766885505354679518826427218391592451892207913486910309042834617441449731804520115911873225234463041179160859463102750848 (-210163239535393756244617/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0611_9 : ReplayLeaf 177 15 := (decodeReplayLeaf 16 3903595573841812262864820763651475750377250066970376506709669679156537955636538619200080053336858318498758756807062873168608870693717980048983969776551095964987338368622634700691377553822251598446030785566662689577971239144665970409330714338631936 (-210189562824859543627983/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0611_10 : ReplayLeaf 177 15 := (decodeReplayLeaf 16 3903672516477103516340948926627439468271799850540094818398616162064323540596516231050432453599319509817560170216055293023758565408391823608008859088367610463421580405967855055272036710468973990534547137984032615096355862707291239353574842841932032 (-210193700542486707366667/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0611_11 : ReplayLeaf 177 15 := (decodeReplayLeaf 16 3902343523897381906582619524257359464784857411273911866248089885218745341814454033132002408542130547604329791790558283605427259164023637746862008606433637310910536326775298618374675497294461840920111393943896206016361177979834413556014592598450432 (-105061069629476933625447/23375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0611_12 : ReplayLeaf 177 15 := (decodeReplayLeaf 16 3902748058788620629147966258285766659153179408648168824745805007047855848965528680059143025697973750968583651974974232262254596605633040095370328942295843807620509854049780294137155052296193771596115291443302551536648643736313630490046768044548352 (-210143922992841235432117/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0611_13 : ReplayLeaf 177 15 := (decodeReplayLeaf 16 3903747948390375911717012480006000694202825908595392055372624467791813790144805458932749137188548276477464031723983235724628239380894869654600852001389921682426684554737123652346692683703034408565297860263072955455677644445476991011369399908900992 (-210197761874235135071253/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0611_14 : ReplayLeaf 177 15 := (decodeReplayLeaf 16 3902973781495945603764057482622970417663760270905350870415646123010039092682267638466589443284500410995420553152033130136747398483045088437625543214709339744552758461998639068328334235635521180714231540087732815158218311996847487177022391719534848 (-210156078455631224827983/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0611_15 : ReplayLeaf 177 15 := (decodeReplayLeaf 16 3902720943933055015609547478572253336205921394742340821946518299073295830243464986545145130395516177069065674219794968604391068620261933483863839113788766137067520020377464450510894154138387104018312280847819127150608815372843538391355796994887808 (-210142461370154423232117/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0611_16 : ReplayLeaf 177 15 := (decodeReplayLeaf 16 3903480524545913347036712237326012542470942224479147208387315214076513899275710024449801855028018304658782281160476549986679629582853454988880441390274983398065048853127088298993760649482353520501151531065175874081634754648605438413584770348327168 (-210183362929987030411251/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0611_17 : ReplayLeaf 177 15 := (decodeReplayLeaf 16 3903314553499170198581584101488102659429828336816014459462448663609265238567778442309746532811385823295680441564534082562718997324052198570391304358949750053419018688759147793822068936712887188722282617639170524104054980199200762736980684780839170 (-210174424510190676183753/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0611_18 : ReplayLeaf 177 15 := (decodeReplayLeaf 16 3903729142505920976025825355846751126516255466193346224661753608619862256496790216238620261450670855941164553663666098051721669642769719940576954719605784351577413995717968830354668978324109019626659858438981358404126007243573829150126453310738562 (-105098374185312988333659/23375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0611_19 : ReplayLeaf 177 15 := (decodeReplayLeaf 16 3902511187994664712819651194088918109902921339676918421086268393747512317749851247288069771893465350203054249993211370153059075471100679742322920425953213370431627632395342083014965861321798145252968028030379103513695263003284188852669876918526212 (-13133198015817843204273/2921875000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0611_20 : ReplayLeaf 177 15 := (decodeReplayLeaf 16 3903150796441594055587622490380387406183515301901123369985197101437558335854794519159703620534310177170915164895604250621968537367245015609897693354444384729636023888187963122400615784817508948372460287806515204925396271551143475399454687854305540 (-52541402475911803895217/11687500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0611_21 : ReplayLeaf 177 15 := (decodeReplayLeaf 16 3901851341082054700906099536754413573851279835576769052745370556493441237857711872984922679633841061946662844011580369488021272035234893577563759862447014625196040395530493974516896836913400251198955043159336630016085134295329617018555016305680644 (-105047820323705524230001/23375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0611_22 : ReplayLeaf 177 15 := (decodeReplayLeaf 16 3902525748229305250063664142487845841821949447561605666863841878245889111022992667073969164774643459021243065513516650536750299472475626093611862029088652470757423052790196430410125335854433939311374734538106358686737982460397907277820120014496004 (-105065974962381738586251/23375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0611_23 : ReplayLeaf 177 15 := (decodeReplayLeaf 16 3903210574149107261809499483190996834969193079147557730134668232596093994647475026921432009554482513635830647495387973001664527255731687048999514501491825532369963132454691708399877885997800969916210817439984748640642948662429039443900151818932354 (-105084414357367044878589/23375000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0611 : ChartTree 177 15 :=
  .split 2 false
    (.split 1 true
      (.split 0 true
        (.split 1 false
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band2Box0611_0)
            (.leaf leaf_relativeHlawka330Band2Box0611_1))
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band2Box0611_2)
            (.leaf leaf_relativeHlawka330Band2Box0611_3)))
        (.leaf leaf_relativeHlawka330Band2Box0611_4))
      (.leaf leaf_relativeHlawka330Band2Box0611_5))
    (.split 1 true
      (.split 0 true
        (.split 2 true
          (.split 1 false
            (.split 0 false
              (.split 2 true
                (.leaf leaf_relativeHlawka330Band2Box0611_6)
                (.leaf leaf_relativeHlawka330Band2Box0611_7))
              (.leaf leaf_relativeHlawka330Band2Box0611_8))
            (.split 0 false
              (.split 2 true
                (.leaf leaf_relativeHlawka330Band2Box0611_9)
                (.split 1 false
                  (.split 2 false
                    (.leaf leaf_relativeHlawka330Band2Box0611_10)
                    (.leaf leaf_relativeHlawka330Band2Box0611_11))
                  (.leaf leaf_relativeHlawka330Band2Box0611_12)))
              (.leaf leaf_relativeHlawka330Band2Box0611_13)))
          (.split 1 false
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band2Box0611_14)
              (.leaf leaf_relativeHlawka330Band2Box0611_15))
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band2Box0611_16)
              (.leaf leaf_relativeHlawka330Band2Box0611_17))))
        (.leaf leaf_relativeHlawka330Band2Box0611_18))
      (.split 0 true
        (.split 2 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band2Box0611_19)
            (.leaf leaf_relativeHlawka330Band2Box0611_20))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band2Box0611_21)
            (.leaf leaf_relativeHlawka330Band2Box0611_22)))
        (.leaf leaf_relativeHlawka330Band2Box0611_23)))

private def supportIndex_relativeHlawka330Band2Box0611 {n : ℕ} (start : ℕ) (h : start+n≤177)
    (j : Fin n) : Fin 177 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band2Box0611_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band2Box0611.support (supportIndex_relativeHlawka330Band2Box0611 0 (by decide) j)).witness).Valid supportGridRelative551d160n64 (551/391:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0611_through128 : ∀ j : Fin 64, ((model_relativeHlawka330Band2Box0611.support (supportIndex_relativeHlawka330Band2Box0611 64 (by decide) j)).witness).Valid supportGridRelative551d160n64 (551/391:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0611_through177 : ∀ j : Fin 49, ((model_relativeHlawka330Band2Box0611.support (supportIndex_relativeHlawka330Band2Box0611 128 (by decide) j)).witness).Valid supportGridRelative551d160n64 (551/391:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0611 : ∀ j, ((model_relativeHlawka330Band2Box0611.support j).witness).Valid supportGridRelative551d160n64 (551/391:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0611 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0611_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0611 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0611_through128 a
    rwa [hEq] at hValid
  by_cases ht177 : j.val<177
  · let a : Fin 49 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0611 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0611_through177 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band2Box0611_0_valid : leaf_relativeHlawka330Band2Box0611_0.Valid model_relativeHlawka330Band2Box0611 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0611) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band2Box0611_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0611_1_valid : leaf_relativeHlawka330Band2Box0611_1.Valid model_relativeHlawka330Band2Box0611 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0611) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band2Box0611_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0611_2_valid : leaf_relativeHlawka330Band2Box0611_2.Valid model_relativeHlawka330Band2Box0611 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0611) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band2Box0611_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0611_3_valid : leaf_relativeHlawka330Band2Box0611_3.Valid model_relativeHlawka330Band2Box0611 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0611) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band2Box0611_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0611_4_valid : leaf_relativeHlawka330Band2Box0611_4.Valid model_relativeHlawka330Band2Box0611 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0611) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka330Band2Box0611_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0611_5_valid : leaf_relativeHlawka330Band2Box0611_5.Valid model_relativeHlawka330Band2Box0611 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0611) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band2Box0611_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0611_6_valid : leaf_relativeHlawka330Band2Box0611_6.Valid model_relativeHlawka330Band2Box0611 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0611) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka330Band2Box0611_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0611_7_valid : leaf_relativeHlawka330Band2Box0611_7.Valid model_relativeHlawka330Band2Box0611 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0611) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band2Box0611_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0611_8_valid : leaf_relativeHlawka330Band2Box0611_8.Valid model_relativeHlawka330Band2Box0611 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0611) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band2Box0611_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0611_9_valid : leaf_relativeHlawka330Band2Box0611_9.Valid model_relativeHlawka330Band2Box0611 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0611) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka330Band2Box0611_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0611_10_valid : leaf_relativeHlawka330Band2Box0611_10.Valid model_relativeHlawka330Band2Box0611 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0611) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band2Box0611_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0611_11_valid : leaf_relativeHlawka330Band2Box0611_11.Valid model_relativeHlawka330Band2Box0611 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0611) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band2Box0611_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0611_12_valid : leaf_relativeHlawka330Band2Box0611_12.Valid model_relativeHlawka330Band2Box0611 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0611) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false true) leaf_relativeHlawka330Band2Box0611_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0611_13_valid : leaf_relativeHlawka330Band2Box0611_13.Valid model_relativeHlawka330Band2Box0611 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0611) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band2Box0611_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0611_14_valid : leaf_relativeHlawka330Band2Box0611_14.Valid model_relativeHlawka330Band2Box0611 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0611) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band2Box0611_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0611_15_valid : leaf_relativeHlawka330Band2Box0611_15.Valid model_relativeHlawka330Band2Box0611 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0611) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band2Box0611_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0611_16_valid : leaf_relativeHlawka330Band2Box0611_16.Valid model_relativeHlawka330Band2Box0611 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0611) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band2Box0611_16 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0611_17_valid : leaf_relativeHlawka330Band2Box0611_17.Valid model_relativeHlawka330Band2Box0611 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0611) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band2Box0611_17 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0611_18_valid : leaf_relativeHlawka330Band2Box0611_18.Valid model_relativeHlawka330Band2Box0611 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0611) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka330Band2Box0611_18 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0611_19_valid : leaf_relativeHlawka330Band2Box0611_19.Valid model_relativeHlawka330Band2Box0611 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0611) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band2Box0611_19 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0611_20_valid : leaf_relativeHlawka330Band2Box0611_20.Valid model_relativeHlawka330Band2Box0611 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0611) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band2Box0611_20 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0611_21_valid : leaf_relativeHlawka330Band2Box0611_21.Valid model_relativeHlawka330Band2Box0611 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0611) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true).bisect 1 false false) leaf_relativeHlawka330Band2Box0611_21 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0611_22_valid : leaf_relativeHlawka330Band2Box0611_22.Valid model_relativeHlawka330Band2Box0611 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0611) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true).bisect 1 false true) leaf_relativeHlawka330Band2Box0611_22 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0611_23_valid : leaf_relativeHlawka330Band2Box0611_23.Valid model_relativeHlawka330Band2Box0611 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0611) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka330Band2Box0611_23 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0611 : tree_relativeHlawka330Band2Box0611.Valid model_relativeHlawka330Band2Box0611 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0611_0_valid,leaf_relativeHlawka330Band2Box0611_1_valid⟩,⟨leaf_relativeHlawka330Band2Box0611_2_valid,leaf_relativeHlawka330Band2Box0611_3_valid⟩⟩,leaf_relativeHlawka330Band2Box0611_4_valid⟩,leaf_relativeHlawka330Band2Box0611_5_valid⟩,⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0611_6_valid,leaf_relativeHlawka330Band2Box0611_7_valid⟩,leaf_relativeHlawka330Band2Box0611_8_valid⟩,⟨⟨leaf_relativeHlawka330Band2Box0611_9_valid,⟨⟨leaf_relativeHlawka330Band2Box0611_10_valid,leaf_relativeHlawka330Band2Box0611_11_valid⟩,leaf_relativeHlawka330Band2Box0611_12_valid⟩⟩,leaf_relativeHlawka330Band2Box0611_13_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band2Box0611_14_valid,leaf_relativeHlawka330Band2Box0611_15_valid⟩,⟨leaf_relativeHlawka330Band2Box0611_16_valid,leaf_relativeHlawka330Band2Box0611_17_valid⟩⟩⟩,leaf_relativeHlawka330Band2Box0611_18_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band2Box0611_19_valid,leaf_relativeHlawka330Band2Box0611_20_valid⟩,⟨leaf_relativeHlawka330Band2Box0611_21_valid,leaf_relativeHlawka330Band2Box0611_22_valid⟩⟩,leaf_relativeHlawka330Band2Box0611_23_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0611 (p : ℝ) (hpa : (55/16 : ℝ)≤p) (hpb : p≤(551/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (2336333/1870000 : ℝ) (397812093/187000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0611.orders model_relativeHlawka330Band2Box0611.signs := by
    simpa only [model_relativeHlawka330Band2Box0611,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0611.orders model_relativeHlawka330Band2Box0611.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0611.orders model_relativeHlawka330Band2Box0611.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0611.caps j).Valid (55/16 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0610_1_valid
    · exact cap_relativeHlawka330Band2Box0610_0_valid
    · exact cap_relativeHlawka330Band2Box0610_2_valid
    · exact cap_relativeHlawka330Band2Box0610_3_valid
    · exact cap_relativeHlawka330Band2Box0610_4_valid
    · exact cap_relativeHlawka330Band2Box0610_7_valid
    · exact cap_relativeHlawka330Band2Box0611_6_valid
    · exact cap_relativeHlawka330Band2Box0611_7_valid
    · exact cap_relativeHlawka330Band2Box0611_8_valid
    · exact cap_relativeHlawka330Band2Box0611_9_valid
    · exact cap_relativeHlawka330Band2Box0611_10_valid
    · exact cap_relativeHlawka330Band2Box0611_11_valid
    · exact cap_relativeHlawka330Band2Box0610_5_valid
    · exact cap_relativeHlawka330Band2Box0610_6_valid
    · exact cap_relativeHlawka330Band2Box0611_14_valid
  have hExtra : model_relativeHlawka330Band2Box0611.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0611.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0611,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0611.signs i (model_relativeHlawka330Band2Box0611.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0611 p (55/16 : ℝ) (551/160:ℚ) (551/391:ℚ) supportGridRelative551d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative551d160n64,support_relativeHlawka330Band2Box0611,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0611 valid_relativeHlawka330Band2Box0611
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (55/16 : ℝ)≤p) (hb : p≤(551/160 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,0,2],![2,0,1]],![![0,2,1],![1,2,0],![2,1,0]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (2336333/1870000 : ℝ) (397812093/187000000 : ℝ) (361943/500000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band2Box0610 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band2Box0611 p ha hb X h he ht

#print axioms solution
