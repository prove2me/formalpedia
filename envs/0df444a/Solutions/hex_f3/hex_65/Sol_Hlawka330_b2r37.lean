-- Prove2me | solution 1 for Hlawka330.b2r37
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:17:13.870402+00:00
-- url     : https://prove2.me/submissions/decb605b-2650-48df-b1a2-a3a43cec207d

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

def gridExponentsRelative2193d640n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10221349710443, 10221349710446), (10444107299544, 10444107299547), (10668260186430, 10668260186433),
  (10893796089348, 10893796089351), (11120703014246, 11120703014249), (11348969243949, 11348969243952), (11578583327891, 11578583327894),
  (11809534072364, 11809534072367), (12041810531264, 12041810531267), (12275401997282, 12275401997285), (12510297993532, 12510297993535),
  (12746488265575, 12746488265578), (12983962773824, 12983962773827), (13222711686302, 13222711686305), (13462725371736, 13462725371739),
  (13703994392963, 13703994392966), (13946509500634, 13946509500637), (14190261627200, 14190261627203), (14435241881154, 14435241881157),
  (14681441541535, 14681441541538), (14928852052652, 14928852052655), (15177465019049, 15177465019052), (15427272200661, 15427272200664),
  (15678265508190, 15678265508193), (15930436998653, 15930436998656), (16183778871120, 16183778871123), (16438283462622, 16438283462625),
  (16693943244214, 16693943244217), (16950750817200, 16950750817203), (17208698909497, 17208698909500), (17467780372143, 17467780372146),
  (17727988175937, 17727988175940), (17989315408199, 17989315408202), (18251755269660, 18251755269663), (18515301071456, 18515301071459),
  (18779946232238, 18779946232241), (19045684275383, 19045684275386), (19312508826305, 19312508826308), (19580413609861, 19580413609864),
  (19849392447848, 19849392447851), (20119439256583, 20119439256586), (20390548044573, 20390548044576), (20662712910255, 20662712910258),
  (20935928039822, 20935928039825), (21210187705110, 21210187705113), (21485486261565, 21485486261568), (21761818146272, 21761818146275),
  (22039177876044, 22039177876047), (22317560045583, 22317560045586), (22596959325686, 22596959325689), (22877370461519, 22877370461522),
  (23158788270936, 23158788270939), (23441207642862, 23441207642865), (23724623535708, 23724623535711), (24009030975853, 24009030975856),
  (24294425056158, 24294425056161), (24580800934534, 24580800934537), (24868153832542, 24868153832545), (25156479034048, 25156479034051),
  (25445771883905, 25445771883908), (25736027786677, 25736027786680), (26027242205407, 26027242205410), (26319410660406, 26319410660409),
  (26612528728091, 26612528728094)
]

def supportGridRelative2193d640n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative2193d640n64[i.val]!⟩

theorem supportGridValidRelative2193d640n64 : supportGridRelative2193d640n64.Valid (2193/1553:ℚ) (2193/1553:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (219/64 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (1122689569039/5000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1540443775467/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (6122689569039/5000000000000 : ℝ) ^ (219/64 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6122689569039/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(219/64:ℚ)) ⟨6122689569039, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (2757164582709/2000000000000 : ℝ) ^ (219/64 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2757164582709/2000000000000:ℚ)) (y:=(3:ℚ)) (p:=(219/64:ℚ)) ⟨2757164582709, 2000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (219/64 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(15435519/12410000:ℚ),(2651894799/1241000000:ℚ),(361943/500000:ℚ),(1122689569039/5000000000000:ℚ),(1540443775467/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band2Box0370_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(189863/100000000:ℚ),(189863/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0370_0_valid : cap_relativeHlawka330Band2Box0370_0.Valid (219/64 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0370_0) (p:=(219/64:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(8123420803/10000000000000:ℚ)⟩,⟨(8123420803/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8123420803/10000000000000:ℚ),(8123420803/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0370_1 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000001233/10000000000000:ℚ),(443/1250000:ℚ),(189863/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0370_1_valid : cap_relativeHlawka330Band2Box0370_1.Valid (219/64 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0370_1) (p:=(219/64:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(8123420803/10000000000000:ℚ)⟩,⟨(757969857/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(757969857/10000000000000:ℚ),(8123420803/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0370_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9998069723089/10000000000000:ℚ),(68857/20000000:ℚ),(189853/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0370_2_valid : cap_relativeHlawka330Band2Box0370_2.Valid (219/64 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0370_2) (p:=(219/64:ℚ)) (caps:=![⟨(757969857/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(757969857/10000000000000:ℚ),(8123420803/10000000000000:ℚ)⟩,⟨(8123420803/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8123420803/10000000000000:ℚ),(8123420803/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0370_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9979381948089/10000000000000:ℚ),(1839307/100000000:ℚ),(94877/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0370_3_valid : cap_relativeHlawka330Band2Box0370_3.Valid (219/64 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0370_3) (p:=(219/64:ℚ)) (caps:=![⟨(8123420803/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8123420803/10000000000000:ℚ),(8123420803/10000000000000:ℚ)⟩,⟨(43530732133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(43530732133/5000000000000:ℚ),(8123420803/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0370_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(202917/20000000:ℚ),(189863/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0370_4_valid : cap_relativeHlawka330Band2Box0370_4.Valid (219/64 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0370_4) (p:=(219/64:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(8123420803/10000000000000:ℚ)⟩,⟨(43530732133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(43530732133/5000000000000:ℚ),(8123420803/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0370_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9979381956559/10000000000000:ℚ),(253501/25000000:ℚ),(1839307/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0370_5_valid : cap_relativeHlawka330Band2Box0370_5.Valid (219/64 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0370_5) (p:=(219/64:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(8123420803/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(43530732133/5000000000000:ℚ)⟩,⟨(43530732133/5000000000000:ℚ),(8123420803/10000000000000:ℚ)⟩,⟨(43530732133/5000000000000:ℚ),(43530732133/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0370_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(202917/20000000:ℚ),(202917/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0370_6_valid : cap_relativeHlawka330Band2Box0370_6.Valid (219/64 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0370_6) (p:=(219/64:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(43530732133/5000000000000:ℚ)⟩,⟨(43530732133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(43530732133/5000000000000:ℚ),(43530732133/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band2Box0370 : ChartReplay 64 108 7 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative2193d640n64 (by decide) (2193/1553:ℚ) 535308282006097861157105458490223359014305967234507193273621262703768054095150834553750829875404537193727050763680958350348530692477615389907029377765078938695797644903864677069971363624488255676693979172701549605187054013388986621005960089499996945671588572230336537150345203032495916401823727401216766856030220412636239132871037329040761245425431837822035724827863422706595013385811239366678237275911616926279456008180021262653540432315909070227368909960768150541811297851051936905906940974403123142730709053204725606096876861776659390576387269619914236264305245241135807116766266199226675970217677608296849176990695268353289885916390534073656188674992434433762116251979645376789879061884311073113574354770618991145592194609456986496980159704977596386396563522941872174898007096933826442049895433127154544458148547999400936559495832582207893024997787263424195044671068348743972671538673699616767940865696729415602474504349903509034375197158020800952089748458470472829542095188135200897143100326020132619779584164395725626832288013317019417941299142965760931354776771044965962811452573244651060186513539302087443963824967865905039117199617962940105057504416617523384359674165628916906698410376953278759621708598475302159018530498668169982414757975441026798450004238124027012185334604786865278430705811445880724615935778071706015679498922806868870461748295539742219382287693661916228151137588708192315182324871149260470850269219297998677839437223187175641594764668822866244626300814645980646026790674602712441237586641734065751266157760830374388636648690029242885324852440356799900608142799993576103543798320435412880409233982905275220960481885823415563363447862396890769692388422146320387583118286229303520378772043419962118603431872735954219233789492976727843239550329399227274261944434544896758104771193264911309176956782089785850885166704314315757162257007582259555687026377687039014335871293273728122550017706284270093193144615063683315687561948724432154382866490777012059913476089024349177142293337723761034235177456801066418560561836738634638092327553773669808333082600344056302264672903571386935550497579162634862627240034082355340370949143657034621205465852075745008149630096349918353575626106445877280089672728410276845521799127385491087672499495549872371123008299111678876267196900831602738014337894337986584965152495950452949102959740101017475222043349501090551929046503231207174117526586203849227497528206530127936247758876088074433289340544542668181177112014861383206100082986320787304026242211316427864706383383284913611190489634375822733061545815945895779554657107718612844706525213600099448372005458816279023672662700171011041457355619559326382963187924239274639447106403171052863287762842611085524043258344985121688441919630520037505236175258577840542735089435343280102083813939 j.val
  caps := ![cap_relativeHlawka330Band2Box0370_0,cap_relativeHlawka330Band2Box0370_1,cap_relativeHlawka330Band2Box0370_2,cap_relativeHlawka330Band2Box0370_3,cap_relativeHlawka330Band2Box0370_4,cap_relativeHlawka330Band2Box0370_5,cap_relativeHlawka330Band2Box0370_6]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0370_0 : ReplayLeaf 108 7 := (decodeReplayLeaf 16 3873522203623171084450669079598096716276844903424842405660212695593175344455819592825223841700643531942992389176516379760390487812605355330102214704569650216250066722731106021813782506420866513188673449976453373637738125859426837599019126805913856 (-692074008377007140334213/155125000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0370_1 : ReplayLeaf 108 7 := (decodeReplayLeaf 16 3873137047648877465395609098670447524032602113878457551206972130923045642670841830632725988878263578525818469203699669409386187180600489765156426051128059846614858542274633423836454468122359587574146322557372780216541830958423964824431477284561152 (-1384010402358166505998947/310250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0370_2 : ReplayLeaf 108 7 := (decodeReplayLeaf 16 3873886782521674727226306581500812918870145028606890937551540677364477755956372578501578433623382705947973137144698973920589112401093590832584824444613659427886797158340002326791841360311890473275146458748731742513542839511219075494514483229409409 (-692139160783039169819229/155125000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0370_3 : ReplayLeaf 108 7 := (decodeReplayLeaf 16 3874704187322192547038149262004936469076609944257711292358626795557430105317531558538192535367257618935908792668435793062169344151335035610275045590919230662451278824334582399009443205601097409510592844762981733284249578899726527147048939483717890 (-1384570394575905428116563/310250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0370_4 : ReplayLeaf 108 7 := (decodeReplayLeaf 16 3874555563531747324899314035052274921064974978903578074979186233203146181773666493915978266076938613528460719041925453360987636960992063512031211783523875235141470728845798285991561373130882501844940385673471247300329722124534226938218262365888768 (-138451728489894576371601/31025000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0370_5 : ReplayLeaf 108 7 := (decodeReplayLeaf 16 3874528136113005679099335667909325825772269861308844331677960802243210127903922075969267019656745762677947378671024320306698093159602056958450223721857310624937241952628040721314824832878253118589879597635548231041986510378149530755832747426734336 (-1384507474807550870951499/310250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0370_6 : ReplayLeaf 108 7 := (decodeReplayLeaf 16 3874368442376724469887919046415613643336969157524365762501493262345971464360633954476057818136935882941990342280108829606056725825841138225170622402109361524460847141861257907665972006962417265136672244177842127766645163447234423570945586722136320 (-1384450432534400514996531/310250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0370_7 : ReplayLeaf 108 7 := (decodeReplayLeaf 16 3873384571637766963904239517184653339392098599824104513906130104883762814547294354765517382440676881995592143972902508234313456849234966965636137545538627120134301488617800778126561402747150980465965587380232965397509178813814867912037012724134016 (-138409885365947790071601/31025000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0370_8 : ReplayLeaf 108 7 := (decodeReplayLeaf 16 3873085813334856029324939755671788327247324898490059002950468206608745150608893729346997357144982508206840454221790349218372620956637879403768700109848750463011185516970120143358081932234584455763731133967322112465861767559475027514062967457681536 (-172999014719688575963121/38781250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0370_9 : ReplayLeaf 108 7 := (decodeReplayLeaf 16 3874550276004677773957385622055047720950269789711506281709516907257263213548155384463754230859930515860836638381993963226964533763434426702250996584431858755299894375423804028824473883324605349920799407092196035526982232505157229837263478110261376 (-1384515405068456810005521/310250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0370_10 : ReplayLeaf 108 7 := (decodeReplayLeaf 16 3874194032124214350990216879821298621481803394261806313617389280984339936760537272721704643288510808595797164822055186405756056469745690258092059869186772557350374956565080425483977468925672732854038188981571314930614825402658516194057893289644162 (-8652425645595364006299/1939062500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0370_11 : ReplayLeaf 108 7 := (decodeReplayLeaf 16 3874031369037756819693389699603176318999797831556321886692160488214431027362330918532771053226998259419327621553510692173277307591464427601475039945199829150006439955404594304230703764655650545118117563647544231513250937350424164899418307285037186 (-1384330002836906354963361/310250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0370_12 : ReplayLeaf 108 7 := (decodeReplayLeaf 16 3873136865320358567131740198391812229138245777769825473273651516679509589750660050266077019195879001521450357416368031017652020351060502757583933402811874610494628868586902467558770262638491175636157931998167645306325243521038296731947956776886534 (-1384010352959504105685489/310250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0370_13 : ReplayLeaf 108 7 := (decodeReplayLeaf 16 3874676785950382710756467024066120240281599946308695208084408191827196641188086804538138712254573638777396239280919490685176848823421393122443894777193616756548335527876144045448945565132075223312369286927641999369616436619396457816491120004325638 (-17307007622460598815723/3878125000000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0370 : ChartTree 108 7 :=
  .split 1 true
    (.split 2 true
      (.split 0 true
        (.split 0 false
          (.split 2 false
            (.split 1 false
              (.split 2 false
                (.leaf leaf_relativeHlawka330Band2Box0370_0)
                (.split 1 false
                  (.leaf leaf_relativeHlawka330Band2Box0370_1)
                  (.split 0 false
                    (.leaf leaf_relativeHlawka330Band2Box0370_2)
                    (.leaf leaf_relativeHlawka330Band2Box0370_3))))
              (.leaf leaf_relativeHlawka330Band2Box0370_4))
            (.split 1 false
              (.leaf leaf_relativeHlawka330Band2Box0370_5)
              (.leaf leaf_relativeHlawka330Band2Box0370_6)))
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band2Box0370_7)
              (.leaf leaf_relativeHlawka330Band2Box0370_8))
            (.leaf leaf_relativeHlawka330Band2Box0370_9)))
        (.split 1 false
          (.leaf leaf_relativeHlawka330Band2Box0370_10)
          (.leaf leaf_relativeHlawka330Band2Box0370_11)))
      (.leaf leaf_relativeHlawka330Band2Box0370_12))
    (.leaf leaf_relativeHlawka330Band2Box0370_13)

private def supportIndex_relativeHlawka330Band2Box0370 {n : ℕ} (start : ℕ) (h : start+n≤108)
    (j : Fin n) : Fin 108 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band2Box0370_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band2Box0370.support (supportIndex_relativeHlawka330Band2Box0370 0 (by decide) j)).witness).Valid supportGridRelative2193d640n64 (2193/1553:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0370_through108 : ∀ j : Fin 44, ((model_relativeHlawka330Band2Box0370.support (supportIndex_relativeHlawka330Band2Box0370 64 (by decide) j)).witness).Valid supportGridRelative2193d640n64 (2193/1553:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0370 : ∀ j, ((model_relativeHlawka330Band2Box0370.support j).witness).Valid supportGridRelative2193d640n64 (2193/1553:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0370 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0370_through64 a
    rwa [hEq] at hValid
  by_cases ht108 : j.val<108
  · let a : Fin 44 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0370 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0370_through108 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band2Box0370_0_valid : leaf_relativeHlawka330Band2Box0370_0.Valid model_relativeHlawka330Band2Box0370 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0370) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band2Box0370_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0370_1_valid : leaf_relativeHlawka330Band2Box0370_1.Valid model_relativeHlawka330Band2Box0370 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0370) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka330Band2Box0370_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0370_2_valid : leaf_relativeHlawka330Band2Box0370_2.Valid model_relativeHlawka330Band2Box0370 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0370) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band2Box0370_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0370_3_valid : leaf_relativeHlawka330Band2Box0370_3.Valid model_relativeHlawka330Band2Box0370 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0370) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band2Box0370_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0370_4_valid : leaf_relativeHlawka330Band2Box0370_4.Valid model_relativeHlawka330Band2Box0370 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0370) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band2Box0370_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0370_5_valid : leaf_relativeHlawka330Band2Box0370_5.Valid model_relativeHlawka330Band2Box0370 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0370) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka330Band2Box0370_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0370_6_valid : leaf_relativeHlawka330Band2Box0370_6.Valid model_relativeHlawka330Band2Box0370 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0370) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) leaf_relativeHlawka330Band2Box0370_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0370_7_valid : leaf_relativeHlawka330Band2Box0370_7.Valid model_relativeHlawka330Band2Box0370 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0370) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band2Box0370_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0370_8_valid : leaf_relativeHlawka330Band2Box0370_8.Valid model_relativeHlawka330Band2Box0370 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0370) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band2Box0370_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0370_9_valid : leaf_relativeHlawka330Band2Box0370_9.Valid model_relativeHlawka330Band2Box0370 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0370) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) leaf_relativeHlawka330Band2Box0370_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0370_10_valid : leaf_relativeHlawka330Band2Box0370_10.Valid model_relativeHlawka330Band2Box0370 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0370) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false) leaf_relativeHlawka330Band2Box0370_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0370_11_valid : leaf_relativeHlawka330Band2Box0370_11.Valid model_relativeHlawka330Band2Box0370 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0370) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka330Band2Box0370_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0370_12_valid : leaf_relativeHlawka330Band2Box0370_12.Valid model_relativeHlawka330Band2Box0370 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0370) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band2Box0370_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0370_13_valid : leaf_relativeHlawka330Band2Box0370_13.Valid model_relativeHlawka330Band2Box0370 ((tailRatioRanges (1/4:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0370) (R:=(tailRatioRanges (1/4:ℚ)).bisect 1 true true) leaf_relativeHlawka330Band2Box0370_13 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0370 : tree_relativeHlawka330Band2Box0370.Valid model_relativeHlawka330Band2Box0370 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0370_0_valid,⟨leaf_relativeHlawka330Band2Box0370_1_valid,⟨leaf_relativeHlawka330Band2Box0370_2_valid,leaf_relativeHlawka330Band2Box0370_3_valid⟩⟩⟩,leaf_relativeHlawka330Band2Box0370_4_valid⟩,⟨leaf_relativeHlawka330Band2Box0370_5_valid,leaf_relativeHlawka330Band2Box0370_6_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band2Box0370_7_valid,leaf_relativeHlawka330Band2Box0370_8_valid⟩,leaf_relativeHlawka330Band2Box0370_9_valid⟩⟩,⟨leaf_relativeHlawka330Band2Box0370_10_valid,leaf_relativeHlawka330Band2Box0370_11_valid⟩⟩,leaf_relativeHlawka330Band2Box0370_12_valid⟩,leaf_relativeHlawka330Band2Box0370_13_valid⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0370 (p : ℝ) (hpa : (219/64 : ℝ)≤p) (hpb : p≤(2193/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (15435519/12410000 : ℝ) (2651894799/1241000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0370.orders model_relativeHlawka330Band2Box0370.signs := by
    simpa only [model_relativeHlawka330Band2Box0370,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0370.orders model_relativeHlawka330Band2Box0370.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0370.orders model_relativeHlawka330Band2Box0370.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0370.caps j).Valid (219/64 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0370_0_valid
    · exact cap_relativeHlawka330Band2Box0370_1_valid
    · exact cap_relativeHlawka330Band2Box0370_2_valid
    · exact cap_relativeHlawka330Band2Box0370_3_valid
    · exact cap_relativeHlawka330Band2Box0370_4_valid
    · exact cap_relativeHlawka330Band2Box0370_5_valid
    · exact cap_relativeHlawka330Band2Box0370_6_valid
  have hExtra : model_relativeHlawka330Band2Box0370.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0370.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0370,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0370.signs i (model_relativeHlawka330Band2Box0370.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0370 p (219/64 : ℝ) (2193/640:ℚ) (2193/1553:ℚ) supportGridRelative2193d640n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative2193d640n64,support_relativeHlawka330Band2Box0370,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0370 valid_relativeHlawka330Band2Box0370
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (219/64 : ℝ)≤p) (hb : p≤(2193/640 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,1,0]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (15435519/12410000 : ℝ) (2651894799/1241000000 : ℝ) (361943/500000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band2Box0370 p ha hb X h he ht

#print axioms solution
