-- Prove2me | solution 1 for Hlawka330.b1r61
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:49:39.924043+00:00
-- url     : https://prove2.me/submissions/54b4bbf7-9f3b-4fce-81f8-5941e831a479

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

def gridExponentsRelative1083d320n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10222505289146, 10222505289149), (10446450927678, 10446450927681), (10671824203495, 10671824203498),
  (10898612705365, 10898612705368), (11126804311474, 11126804311477), (11356387178560, 11356387178563), (11587349731617, 11587349731620),
  (11819680654111, 11819680654114), (12053368878690, 12053368878693), (12288403578346, 12288403578349), (12524774158013, 12524774158016),
  (12762470246557, 12762470246560), (13001481689154, 13001481689157), (13241798540021, 13241798540024), (13483411055475, 13483411055478),
  (13726309687320, 13726309687323), (13970485076518, 13970485076521), (14215928047150, 14215928047153), (14462629600635, 14462629600638),
  (14710580910202, 14710580910205), (14959773315602, 14959773315605), (15210198318034, 15210198318037), (15461847575289, 15461847575292),
  (15714712897098, 15714712897101), (15968786240660, 15968786240663), (16224059706357, 16224059706360), (16480525533642, 16480525533645),
  (16738176097081, 16738176097084), (16997003902556, 16997003902559), (17257001583612, 17257001583615), (17518161897947, 17518161897950),
  (17780477724027, 17780477724030), (18043942057837, 18043942057840), (18308548009742, 18308548009745), (18574288801476, 18574288801479),
  (18841157763224, 18841157763227), (19109148330824, 19109148330827), (19378254043058, 19378254043061), (19648468539043, 19648468539046),
  (19919785555713, 19919785555716), (20192198925384, 20192198925387), (20465702573409, 20465702573412), (20740290515904, 20740290515907),
  (21015956857557, 21015956857560), (21292695789506, 21292695789509), (21570501587291, 21570501587294), (21849368608868, 21849368608871),
  (22129291292687, 22129291292690), (22410264155838, 22410264155841), (22692281792250, 22692281792253), (22975338870947, 22975338870950),
  (23259430134360, 23259430134363), (23544550396693, 23544550396696), (23830694542335, 23830694542338), (24117857524324, 24117857524327),
  (24406034362853, 24406034362856), (24695220143824, 24695220143827), (24985410017448, 24985410017451), (25276599196876, 25276599196879),
  (25568782956881, 25568782956884), (25861956632570, 25861956632573), (26156115618139, 26156115618142), (26451255365661, 26451255365664),
  (26747371383903, 26747371383906)
]

def supportGridRelative1083d320n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative1083d320n64[i.val]!⟩

theorem supportGridValidRelative1083d320n64 : supportGridRelative1083d320n64.Valid (1083/763:ℚ) (1083/763:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (541/160 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2275217724087/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1563885530377/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12275217724087/10000000000000 : ℝ) ^ (541/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12275217724087/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(541/160:ℚ)) ⟨12275217724087, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (216235988351/156250000000 : ℝ) ^ (541/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(216235988351/156250000000:ℚ)) (y:=(3:ℚ)) (p:=(541/160:ℚ)) ⟨216235988351, 156250000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (541/160 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(278303423/226543750:ℚ),(9809701431/4530875000:ℚ),(720403/1000000:ℚ),(2275217724087/10000000000000:ℚ),(1563885530377/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band1Box0610_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2000000000447/2000000000000:ℚ),(52269/25000000:ℚ),(52269/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0610_0_valid : cap_relativeHlawka330Band1Box0610_0.Valid (541/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0610_0) (p:=(541/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(8839485373/10000000000000:ℚ)⟩,⟨(8839485373/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8839485373/10000000000000:ℚ),(8839485373/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0610_1 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1247259347459/1250000000000:ℚ),(981547/50000000:ℚ),(104473/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0610_1_valid : cap_relativeHlawka330Band1Box0610_1.Valid (541/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0610_1) (p:=(541/160:ℚ)) (caps:=![⟨(8839485373/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8839485373/10000000000000:ℚ),(8839485373/10000000000000:ℚ)⟩,⟨(23026326743/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(23026326743/2500000000000:ℚ),(8839485373/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0610_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(156250000073/156250000000:ℚ),(217217/20000000:ℚ),(52269/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0610_2_valid : cap_relativeHlawka330Band1Box0610_2.Valid (541/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0610_2) (p:=(541/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(8839485373/10000000000000:ℚ)⟩,⟨(23026326743/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(23026326743/2500000000000:ℚ),(8839485373/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0610_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1247259347459/1250000000000:ℚ),(1085413/100000000:ℚ),(981547/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0610_3_valid : cap_relativeHlawka330Band1Box0610_3.Valid (541/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0610_3) (p:=(541/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(8839485373/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(23026326743/2500000000000:ℚ)⟩,⟨(23026326743/2500000000000:ℚ),(8839485373/10000000000000:ℚ)⟩,⟨(23026326743/2500000000000:ℚ),(23026326743/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0610_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(156250000073/156250000000:ℚ),(217217/20000000:ℚ),(217217/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0610_4_valid : cap_relativeHlawka330Band1Box0610_4.Valid (541/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0610_4) (p:=(541/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(23026326743/2500000000000:ℚ)⟩,⟨(23026326743/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(23026326743/2500000000000:ℚ),(23026326743/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0610_5 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(156250000073/156250000000:ℚ),(52269/25000000:ℚ),(217217/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0610_5_valid : cap_relativeHlawka330Band1Box0610_5.Valid (541/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0610_5) (p:=(541/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(23026326743/2500000000000:ℚ)⟩,⟨(8839485373/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8839485373/10000000000000:ℚ),(23026326743/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0610_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1247259347459/1250000000000:ℚ),(981547/50000000:ℚ),(1085413/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0610_6_valid : cap_relativeHlawka330Band1Box0610_6.Valid (541/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0610_6) (p:=(541/160:ℚ)) (caps:=![⟨(8839485373/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8839485373/10000000000000:ℚ),(23026326743/2500000000000:ℚ)⟩,⟨(23026326743/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(23026326743/2500000000000:ℚ),(23026326743/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0610 : ChartReplay 64 70 7 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative1083d320n64 (by decide) (1083/763:ℚ) 422949697709978801241141897408714525376643472342227111977666817328279935710922708043806317326528517594301496242770703622761369540534583184218638838986706260131431106808291000780316719290176282066669553850364529777626937151107490294091634652705855218808922864138549412146597652894831133807741540165020120633998993146959515489862973964674549016033076024062199675421146130961562444652151605133010747267455877955936334024357913169840452077824721682844965339213193372523846663814526108398895769100475111594826336235581617732333352850658326619623044449680329774465162491024879620392995950886834825223758469703614734579695773062786895615122544313011451526134766469239480892783448306774476661408980832448116963355081746658371808123725362671504321201446979759187508515395515241840739511728305808761332231216161922239859910248237575023286246150142499218258098273446812806287621612859085111456387008113647399413215042522225938635773713264553804832536284918307644642378733305515848729210959117531716292980615283187092600281245769860609987558594724064262210011897546522444910716268471454079769156067423570425153059986821335764346212973540654208642296297562310788541969635494839266638630945103618784250974763193171718917861114036725821975533712188943316252099973743622717178773477958066119530103432209133625608227595782435110879811154754921272891069642623219175688196667990414349883181810033299935701235134715047245468308993631278481225358169964883157650477905953340022721213877408796764590830291320414021358802553088891530984029653069299628703220047835933618100034237766313646051402907992043704556847195551035886841293988226197672836867806919261901998555690578643833823300073856649310384424341663193286491510525245894296431028053388850917842679904412654399043135445802595523257338869241868831987197180467171560511326376097124 j.val
  caps := ![cap_relativeHlawka330Band1Box0610_0,cap_relativeHlawka330Band1Box0610_1,cap_relativeHlawka330Band1Box0610_2,cap_relativeHlawka330Band1Box0610_3,cap_relativeHlawka330Band1Box0610_4,cap_relativeHlawka330Band1Box0610_5,cap_relativeHlawka330Band1Box0610_6]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0610_0 : ReplayLeaf 70 7 := (decodeReplayLeaf 16 3794575569524874184540538094440874489776234541825847319373720315441072555924464584794055389907848220888364852454849141014225976425138224703513345392994881460933026728380514439884721891040576399960443998857920122540108273879712224575997330911871232 (-1584163415047626018957/362470000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0610_1 : ReplayLeaf 70 7 := (decodeReplayLeaf 16 3790493103735274226439205073827086025135267894102143272665905114721662413260311278844132872396349866455742983392860240094604867369947482156830928283330864355765853462015129834662116277045820202297662405398067020147070593235868895093703354780696832 (-1978073822635872870942597/453087500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0610_2 : ReplayLeaf 70 7 := (decodeReplayLeaf 16 3794597370806437785225804542417839446887316172733031149179668512676920812076285245507287695648190398132449480574896388148010280284720539294420019499627942492451280746672508132484582381816557058854340161296657897319850994200110661390008453229134080 (-3960431314791377705216703/906175000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0610_3 : ReplayLeaf 70 7 := (decodeReplayLeaf 16 3794786263152793672691207208163752546629632327846246346631803478795333739490472502990134026994036398435769855216728774444825422485418664765480653769776097938896140245341680048491566693895499479212669396794803994555044915370225837367474391570710656 (-3960628438362697959611703/906175000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0610_4 : ReplayLeaf 70 7 := (decodeReplayLeaf 16 3791415008824483021209929001624308740227435293036165050971861722152021281050241797132507484609693009838678397293819793390410127693543463948953219642092719829963537095428443233978838393181744799853607219972896387423994629683315683144940175964426368 (-30914920638922746971529/7079492187500000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0610_5 : ReplayLeaf 70 7 := (decodeReplayLeaf 16 3794257718821262861484688731497549924443206424491782331111709417391295507806190941864980336573914199541758056993880154153546112406765888568719536985932564757116123624812170628378156626172663543818196603608411112563717179987003263552846804701888770 (-495009592943835689931339/113271875000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0610_6 : ReplayLeaf 70 7 := (decodeReplayLeaf 16 3793075214183613080859517335834179643752582857130658246701926010456152257354156044361640128457973377200415442468881331833254000731561553578713688061575524253042745668532328782847665950033089645554224139261745168939599186371995797223936064801161474 (-989710656538508090965803/226543750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0610_7 : ReplayLeaf 70 7 := (decodeReplayLeaf 16 3794450257738011792577949424254550224328887479274993314286227016728735703969691524695032602496208992509373677778243080979485807326032111003628550552901385978450858730711734929228914229746290016447309674652096181629811014848170622159772989988937858 (-792055551482276291409/181235000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0610_8 : ReplayLeaf 70 7 := (decodeReplayLeaf 16 3791591893535473712743688831005474751296209507928986158091964038602265186830874567518142155634368107489112228289934361610018582019212108764865292025918687370162013594371009276686128786096132574159292089991747905325213955947581093719817044230492290 (-989323603901655385274553/226543750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0610_9 : ReplayLeaf 70 7 := (decodeReplayLeaf 16 3787083378089317656962897134896259487657737516867896662678372052752462148885539812310987256826918181223892422910139951013874601544290329173795929258232674006889727426205581800285978344982657552398864986602562784398881740603690314093003166087401602 (-988147232656950629126577/226543750000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0610 : ChartTree 70 7 :=
  .split 0 true
    (.split 2 true
      (.split 1 true
        (.split 0 false
          (.split 2 false
            (.split 1 false
              (.leaf leaf_relativeHlawka330Band1Box0610_0)
              (.leaf leaf_relativeHlawka330Band1Box0610_1))
            (.leaf leaf_relativeHlawka330Band1Box0610_2))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band1Box0610_3)
            (.leaf leaf_relativeHlawka330Band1Box0610_4)))
        (.leaf leaf_relativeHlawka330Band1Box0610_5))
      (.leaf leaf_relativeHlawka330Band1Box0610_6))
    (.split 2 true
      (.split 1 false
        (.leaf leaf_relativeHlawka330Band1Box0610_7)
        (.leaf leaf_relativeHlawka330Band1Box0610_8))
      (.leaf leaf_relativeHlawka330Band1Box0610_9))

private def supportIndex_relativeHlawka330Band1Box0610 {n : ℕ} (start : ℕ) (h : start+n≤70)
    (j : Fin n) : Fin 70 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0610_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0610.support (supportIndex_relativeHlawka330Band1Box0610 0 (by decide) j)).witness).Valid supportGridRelative1083d320n64 (1083/763:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0610_through70 : ∀ j : Fin 6, ((model_relativeHlawka330Band1Box0610.support (supportIndex_relativeHlawka330Band1Box0610 64 (by decide) j)).witness).Valid supportGridRelative1083d320n64 (1083/763:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0610 : ∀ j, ((model_relativeHlawka330Band1Box0610.support j).witness).Valid supportGridRelative1083d320n64 (1083/763:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0610 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0610_through64 a
    rwa [hEq] at hValid
  by_cases ht70 : j.val<70
  · let a : Fin 6 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0610 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0610_through70 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0610_0_valid : leaf_relativeHlawka330Band1Box0610_0.Valid model_relativeHlawka330Band1Box0610 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0610) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka330Band1Box0610_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0610_1_valid : leaf_relativeHlawka330Band1Box0610_1.Valid model_relativeHlawka330Band1Box0610 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0610) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band1Box0610_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0610_2_valid : leaf_relativeHlawka330Band1Box0610_2.Valid model_relativeHlawka330Band1Box0610 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0610) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0610_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0610_3_valid : leaf_relativeHlawka330Band1Box0610_3.Valid model_relativeHlawka330Band1Box0610 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0610) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false) leaf_relativeHlawka330Band1Box0610_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0610_4_valid : leaf_relativeHlawka330Band1Box0610_4.Valid model_relativeHlawka330Band1Box0610 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0610) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true) leaf_relativeHlawka330Band1Box0610_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0610_5_valid : leaf_relativeHlawka330Band1Box0610_5.Valid model_relativeHlawka330Band1Box0610 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0610) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka330Band1Box0610_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0610_6_valid : leaf_relativeHlawka330Band1Box0610_6.Valid model_relativeHlawka330Band1Box0610 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0610) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka330Band1Box0610_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0610_7_valid : leaf_relativeHlawka330Band1Box0610_7.Valid model_relativeHlawka330Band1Box0610 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0610) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band1Box0610_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0610_8_valid : leaf_relativeHlawka330Band1Box0610_8.Valid model_relativeHlawka330Band1Box0610 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0610) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band1Box0610_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0610_9_valid : leaf_relativeHlawka330Band1Box0610_9.Valid model_relativeHlawka330Band1Box0610 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0610) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka330Band1Box0610_9 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0610 : tree_relativeHlawka330Band1Box0610.Valid model_relativeHlawka330Band1Box0610 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0610_0_valid,leaf_relativeHlawka330Band1Box0610_1_valid⟩,leaf_relativeHlawka330Band1Box0610_2_valid⟩,⟨leaf_relativeHlawka330Band1Box0610_3_valid,leaf_relativeHlawka330Band1Box0610_4_valid⟩⟩,leaf_relativeHlawka330Band1Box0610_5_valid⟩,leaf_relativeHlawka330Band1Box0610_6_valid⟩,⟨⟨leaf_relativeHlawka330Band1Box0610_7_valid,leaf_relativeHlawka330Band1Box0610_8_valid⟩,leaf_relativeHlawka330Band1Box0610_9_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0610 (p : ℝ) (hpa : (541/160 : ℝ)≤p) (hpb : p≤(1083/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (278303423/226543750 : ℝ) (9809701431/4530875000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0610.orders model_relativeHlawka330Band1Box0610.signs := by
    simpa only [model_relativeHlawka330Band1Box0610,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0610.orders model_relativeHlawka330Band1Box0610.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0610.orders model_relativeHlawka330Band1Box0610.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0610.caps j).Valid (541/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0610_0_valid
    · exact cap_relativeHlawka330Band1Box0610_1_valid
    · exact cap_relativeHlawka330Band1Box0610_2_valid
    · exact cap_relativeHlawka330Band1Box0610_3_valid
    · exact cap_relativeHlawka330Band1Box0610_4_valid
    · exact cap_relativeHlawka330Band1Box0610_5_valid
    · exact cap_relativeHlawka330Band1Box0610_6_valid
  have hExtra : model_relativeHlawka330Band1Box0610.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0610.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0610,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0610.signs i (model_relativeHlawka330Band1Box0610.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0610 p (541/160 : ℝ) (1083/320:ℚ) (1083/763:ℚ) supportGridRelative1083d320n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative1083d320n64,support_relativeHlawka330Band1Box0610,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0610 valid_relativeHlawka330Band1Box0610
private def cap_relativeHlawka330Band1Box0611_1 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2000000000447/2000000000000:ℚ),(20071/50000000:ℚ),(52269/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0611_1_valid : cap_relativeHlawka330Band1Box0611_1.Valid (541/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0611_1) (p:=(541/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(8839485373/10000000000000:ℚ)⟩,⟨(424169379/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(424169379/5000000000000:ℚ),(8839485373/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0611_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1999577665447/2000000000000:ℚ),(37801/10000000:ℚ),(26133/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0611_2_valid : cap_relativeHlawka330Band1Box0611_2.Valid (541/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0611_2) (p:=(541/160:ℚ)) (caps:=![⟨(424169379/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(424169379/5000000000000:ℚ),(8839485373/10000000000000:ℚ)⟩,⟨(8839485373/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8839485373/10000000000000:ℚ),(8839485373/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0611_3 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(1999577665447/2000000000000:ℚ),(37801/10000000:ℚ),(2007/5000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0611_3_valid : cap_relativeHlawka330Band1Box0611_3.Valid (541/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0611_3) (p:=(541/160:ℚ)) (caps:=![⟨(424169379/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(424169379/5000000000000:ℚ),(424169379/5000000000000:ℚ)⟩,⟨(8839485373/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8839485373/10000000000000:ℚ),(424169379/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0611_4 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(312368028439/312500000000:ℚ),(94497/25000000:ℚ),(94497/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0611_4_valid : cap_relativeHlawka330Band1Box0611_4.Valid (541/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0611_4) (p:=(541/160:ℚ)) (caps:=![⟨(424169379/5000000000000:ℚ),(424169379/5000000000000:ℚ)⟩,⟨(424169379/5000000000000:ℚ),(8839485373/10000000000000:ℚ)⟩,⟨(8839485373/10000000000000:ℚ),(424169379/5000000000000:ℚ)⟩,⟨(8839485373/10000000000000:ℚ),(8839485373/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0611 : ChartReplay 64 126 9 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative1083d320n64 (by decide) (1083/763:ℚ) 2528348871315602698905071039386843224664031102446875086490568608545648344437002608525327654328985738151398769718538089223733947391266552761837731713108942535119069295548509604037928839275914218969974145443939921144256442816212025019886377368498961288432280041536189700873390342865616552675924675388897499425534733245263768646914047645215992899980012473811365737550435057315354660783527452549164276418273856535945332414937086841096694051804145935366204712020829595777505031085175473398981112416064537067283188672940146526570711747868419433409984685664306750327595407875529813922310005999517210428256570432718455258506034436276585748714407693737740333853915710396333210483671446067148522379821493852434094609731496477636388043256691208490682310800890645601750180757252051063025501613746183239320125088009617281713979498694407188714993621526850365062985100338063333977573444250586317653526410597168160963842934158192961013291417909794902665431989171532253298328871876458030220309524759641135019182311746288864980252576543349166708055880264076763658281214091166953957710748712714479929951457422386622326068640562598237256074004214241207854546376572982846936209746875901522800433449437931693084311172124832708317575219670624357792245944312233757875199880983027435577423102495513123117102699653389574508907829722443943896082396267887205126287411577515920310415951783264708627509428514418966860668174925556931950891125377405700876801365623060320814877770602615771355099838209853019663117502073185552843298762504616117131655531276135997820402767354421272595195792736152930802419751285852062831186535173903750501880161563810660327270625747759987381188164334623532771345224157470198151526374118523277038120204390532519794620198669751973685322101248764885670426739855484031064658332693539545237373267607005216685204728312545526745281891328254528551054503846863938422508283037786805579968817112112978463895254697467660051890658991268574633478540379502419241881284361601606671374803858830993895363984299503649730569512359958926691971785696799836920215318322344238226771916261703772992148347636567597866074683702382679085393527468086462408096537852705484934996134451857515392811740140872379309719154230478765876769247458328399011248066065150966678681862652192295071094669001910365640587195011748875107494060561261628981448110410600284517670663078135409278755145553525516468379542855202926420879124648975936832322014384444309170090319643612964496310890276571207143509101896977344624411097394570577388640485891985167806351547501935527082394038356384072649308563146488693206044640493548290437035027477965754849587891546659850375503451961072665917968480878351840266715944391134568436245875841125331237958126880055050387652051987268384889650315731295419704840384402062750662142119645213920659665294109302823924801868141524981576000429670461197811741963422523979824614309116440140409221622028673100792861612062904117442490981560317638351666225425702221925833815392556758305534333459702770087512361598237389026192951243225281895327154788232173788302838965329293031096066757706406581440605015404472530554986922317540677064727733019655983393730659892263549146694132042260667892255610581429154925455247031611746265529509075506928096221320371818823308362127052836892452914358489934601861 j.val
  caps := ![cap_relativeHlawka330Band1Box0610_0,cap_relativeHlawka330Band1Box0611_1,cap_relativeHlawka330Band1Box0611_2,cap_relativeHlawka330Band1Box0611_3,cap_relativeHlawka330Band1Box0611_4,cap_relativeHlawka330Band1Box0610_1,cap_relativeHlawka330Band1Box0610_2,cap_relativeHlawka330Band1Box0610_3,cap_relativeHlawka330Band1Box0610_4]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0611_0 : ReplayLeaf 126 9 := (decodeReplayLeaf 16 3794219872629969988780367531452070003081591635046883838132025565323310013063030112498772464244093180317227907538314362339960766243366569689429039647176615710453936473140516674733256192832191483349472168315498264944490184205432406806367340156109056 (-792007457303841060010737/181235000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0611_1 : ReplayLeaf 126 9 := (decodeReplayLeaf 16 3793727533533054733405382775132341580679677402679717436214423842444647965299463862095739274324695071727486833500744336755624625031006670060203965052194483461635742794442655647685942514644073503582644916121180173463532750617341496748524373063975168 (-395952344230647502693329/90617500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0611_2 : ReplayLeaf 126 9 := (decodeReplayLeaf 16 3794311766203873246349005353934700741785845305228027799061347074555179197771865109142299307207789022278978266059901558793671817057245198556149548256039910385498847538729338552276450608329954292347970631553231142966424699809361501332673810923237505 (-396013326022493288207079/90617500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0611_3 : ReplayLeaf 126 9 := (decodeReplayLeaf 16 3794547412792053848176750257812551835711058700212952711921265933257392987927781099723027384119561562679639744934127451274530546951614612431628990026774257315537740167061119424500368333902195831329769434660622195591856171685671096856223713069899907 (-792075846675794357355237/181235000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0611_4 : ReplayLeaf 126 9 := (decodeReplayLeaf 16 3794748182539118847780263972549767865030357180823109934087211124517259191630835531511413321487351388322705172086938459235754956517263758393782129459862391757579461337814948590305620769427870752737383350002311718264344968272100368547056148873953540 (-792117740322125407446579/181235000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0611_5 : ReplayLeaf 126 9 := (decodeReplayLeaf 16 3794756361275571754822568238801155955754933722404223348961631135188939740303173124918358299796106318566359044555021924898152206376850389648716271202574119831715791292836552214717770076263651671056768373477932799969950145621324624563284329188507908 (-3960597342172157646094167/906175000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0611_6 : ReplayLeaf 126 9 := (decodeReplayLeaf 16 3794807803965043628614224375900301740002448724648454267103952828983531773255176006657633587451571725856230170496891314916841050083604397166556977596625123702351361987327250372188680920299465948495566329309703409663682705792277001936472462102577408 (-247540682522448641682381/56635937500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0611_7 : ReplayLeaf 126 9 := (decodeReplayLeaf 16 3794771442448839923208290021877096126042234978465743727607191463768219024305237680033525936205669309187604822988107237925115347125498788654275969145762286736196514950086050896788385547177337560966831865518663966291576568336388332927232718190887168 (-1980306470237864017707597/453087500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0611_8 : ReplayLeaf 126 9 := (decodeReplayLeaf 16 3794601876925566027486413537631480015661882620572925036848796748130768804057800913200272638083632334280420631339145248839134082126157915060866340842813785247836292202361720395981051734758976635146365404009285490801804536587237888761294809474482432 (-3960435979192034294584203/906175000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0611_9 : ReplayLeaf 126 9 := (decodeReplayLeaf 16 3793766109038426461061768758045120320562657013974038973013567826674692804163957862353766094043633591088661685492936874761430804427610445165910418147814469065286203333816711218065706441392765659854059944102137524615691762684285004634677858583425152 (-1979781834777684608960097/453087500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0611_10 : ReplayLeaf 126 9 := (decodeReplayLeaf 16 3793258428298928752937736940121895751907840406033988146055600188859975205452116768356789628609384973460429523225301798879553601983153384167155598820311265345611982088286186284586416846607087487811907705822866208462218176355699804576999058943152256 (-3959033816827540820065797/906175000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0611_11 : ReplayLeaf 126 9 := (decodeReplayLeaf 16 3794766780048122931215379605296908578644291024306019284525829650628318525481478215853164657744663535650306874834785496112055052903188123035724089965415991428644308007655836068998445325015092502263897066967443968066977525899774912664004735917437056 (-990152027646007632100803/226543750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0611_12 : ReplayLeaf 126 9 := (decodeReplayLeaf 16 3794481540102597886679325400927843736386191274666447612453817215266676459562876341959536384879394904013151418700501616422961948399428320098319084918709884842333017301612878469428249710605260508252048432363787373918382665855306587670012160931344514 (-3960310471574881772644203/906175000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0611_13 : ReplayLeaf 126 9 := (decodeReplayLeaf 16 3794168872738331226743949659822318145994534567514468451858187206402090177436220893547150183147163826140297669782728712426057748933197318725844684175695829118765431127877049012436307398572701753813910738874326045247298126420935988351090579503534210 (-247499003325364925261607/56635937500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0611_14 : ReplayLeaf 126 9 := (decodeReplayLeaf 16 3793414605699474145485608196577449047819272064836749424200119539799139027057754091956618447499645439584335079088258176548357626740054957703157654490669635456236604168155943048632531648119893480562366854654617160254980196017179309100478522773946632 (-989799204409006279627827/226543750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0611_15 : ReplayLeaf 126 9 := (decodeReplayLeaf 16 3794328696709268944951976708919904774686979486524611720430403752019597146870662266838503665101531791589114908960712028106672635574548191938427313964373468827136309528149645568652209587493571532059832670645535830229145089951530342680443622658359558 (-990037713612568691955327/226543750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0611_16 : ReplayLeaf 126 9 := (decodeReplayLeaf 16 3791235753842736657558365227310813144284684083778166714027615555335174658402902937888700843739108815769819034238027513620013598909754909869337324835446361897706411105968719321036218264261445856822663809507749010584162546688725948353630049264816258 (-61826919066709486738497/14158984375000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0611 : ChartTree 126 9 :=
  .split 1 true
    (.split 2 true
      (.split 0 true
        (.split 0 false
          (.split 2 false
            (.split 1 false
              (.split 2 false
                (.leaf leaf_relativeHlawka330Band1Box0611_0)
                (.split 1 false
                  (.leaf leaf_relativeHlawka330Band1Box0611_1)
                  (.split 0 false
                    (.leaf leaf_relativeHlawka330Band1Box0611_2)
                    (.split 0 true
                      (.leaf leaf_relativeHlawka330Band1Box0611_3)
                      (.split 1 true
                        (.leaf leaf_relativeHlawka330Band1Box0611_4)
                        (.leaf leaf_relativeHlawka330Band1Box0611_5))))))
              (.leaf leaf_relativeHlawka330Band1Box0611_6))
            (.split 1 false
              (.leaf leaf_relativeHlawka330Band1Box0611_7)
              (.leaf leaf_relativeHlawka330Band1Box0611_8)))
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band1Box0611_9)
              (.leaf leaf_relativeHlawka330Band1Box0611_10))
            (.leaf leaf_relativeHlawka330Band1Box0611_11)))
        (.split 1 false
          (.leaf leaf_relativeHlawka330Band1Box0611_12)
          (.leaf leaf_relativeHlawka330Band1Box0611_13)))
      (.leaf leaf_relativeHlawka330Band1Box0611_14))
    (.split 0 true
      (.leaf leaf_relativeHlawka330Band1Box0611_15)
      (.leaf leaf_relativeHlawka330Band1Box0611_16))

private def supportIndex_relativeHlawka330Band1Box0611 {n : ℕ} (start : ℕ) (h : start+n≤126)
    (j : Fin n) : Fin 126 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0611_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0611.support (supportIndex_relativeHlawka330Band1Box0611 0 (by decide) j)).witness).Valid supportGridRelative1083d320n64 (1083/763:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0611_through126 : ∀ j : Fin 62, ((model_relativeHlawka330Band1Box0611.support (supportIndex_relativeHlawka330Band1Box0611 64 (by decide) j)).witness).Valid supportGridRelative1083d320n64 (1083/763:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0611 : ∀ j, ((model_relativeHlawka330Band1Box0611.support j).witness).Valid supportGridRelative1083d320n64 (1083/763:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0611 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0611_through64 a
    rwa [hEq] at hValid
  by_cases ht126 : j.val<126
  · let a : Fin 62 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0611 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0611_through126 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0611_0_valid : leaf_relativeHlawka330Band1Box0611_0.Valid model_relativeHlawka330Band1Box0611 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0611) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band1Box0611_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0611_1_valid : leaf_relativeHlawka330Band1Box0611_1.Valid model_relativeHlawka330Band1Box0611 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0611) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka330Band1Box0611_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0611_2_valid : leaf_relativeHlawka330Band1Box0611_2.Valid model_relativeHlawka330Band1Box0611 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0611) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band1Box0611_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0611_3_valid : leaf_relativeHlawka330Band1Box0611_3.Valid model_relativeHlawka330Band1Box0611 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0611) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false) leaf_relativeHlawka330Band1Box0611_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0611_4_valid : leaf_relativeHlawka330Band1Box0611_4.Valid model_relativeHlawka330Band1Box0611 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0611) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false) leaf_relativeHlawka330Band1Box0611_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0611_5_valid : leaf_relativeHlawka330Band1Box0611_5.Valid model_relativeHlawka330Band1Box0611 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0611) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true) leaf_relativeHlawka330Band1Box0611_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0611_6_valid : leaf_relativeHlawka330Band1Box0611_6.Valid model_relativeHlawka330Band1Box0611 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0611) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band1Box0611_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0611_7_valid : leaf_relativeHlawka330Band1Box0611_7.Valid model_relativeHlawka330Band1Box0611 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0611) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka330Band1Box0611_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0611_8_valid : leaf_relativeHlawka330Band1Box0611_8.Valid model_relativeHlawka330Band1Box0611 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0611) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) leaf_relativeHlawka330Band1Box0611_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0611_9_valid : leaf_relativeHlawka330Band1Box0611_9.Valid model_relativeHlawka330Band1Box0611 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0611) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band1Box0611_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0611_10_valid : leaf_relativeHlawka330Band1Box0611_10.Valid model_relativeHlawka330Band1Box0611 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0611) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0611_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0611_11_valid : leaf_relativeHlawka330Band1Box0611_11.Valid model_relativeHlawka330Band1Box0611 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0611) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) leaf_relativeHlawka330Band1Box0611_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0611_12_valid : leaf_relativeHlawka330Band1Box0611_12.Valid model_relativeHlawka330Band1Box0611 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0611) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false) leaf_relativeHlawka330Band1Box0611_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0611_13_valid : leaf_relativeHlawka330Band1Box0611_13.Valid model_relativeHlawka330Band1Box0611 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0611) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka330Band1Box0611_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0611_14_valid : leaf_relativeHlawka330Band1Box0611_14.Valid model_relativeHlawka330Band1Box0611 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0611) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band1Box0611_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0611_15_valid : leaf_relativeHlawka330Band1Box0611_15.Valid model_relativeHlawka330Band1Box0611 (((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0611) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true false) leaf_relativeHlawka330Band1Box0611_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0611_16_valid : leaf_relativeHlawka330Band1Box0611_16.Valid model_relativeHlawka330Band1Box0611 (((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0611) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka330Band1Box0611_16 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0611 : tree_relativeHlawka330Band1Box0611.Valid model_relativeHlawka330Band1Box0611 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0611_0_valid,⟨leaf_relativeHlawka330Band1Box0611_1_valid,⟨leaf_relativeHlawka330Band1Box0611_2_valid,⟨leaf_relativeHlawka330Band1Box0611_3_valid,⟨leaf_relativeHlawka330Band1Box0611_4_valid,leaf_relativeHlawka330Band1Box0611_5_valid⟩⟩⟩⟩⟩,leaf_relativeHlawka330Band1Box0611_6_valid⟩,⟨leaf_relativeHlawka330Band1Box0611_7_valid,leaf_relativeHlawka330Band1Box0611_8_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band1Box0611_9_valid,leaf_relativeHlawka330Band1Box0611_10_valid⟩,leaf_relativeHlawka330Band1Box0611_11_valid⟩⟩,⟨leaf_relativeHlawka330Band1Box0611_12_valid,leaf_relativeHlawka330Band1Box0611_13_valid⟩⟩,leaf_relativeHlawka330Band1Box0611_14_valid⟩,⟨leaf_relativeHlawka330Band1Box0611_15_valid,leaf_relativeHlawka330Band1Box0611_16_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0611 (p : ℝ) (hpa : (541/160 : ℝ)≤p) (hpb : p≤(1083/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (278303423/226543750 : ℝ) (9809701431/4530875000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0611.orders model_relativeHlawka330Band1Box0611.signs := by
    simpa only [model_relativeHlawka330Band1Box0611,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0611.orders model_relativeHlawka330Band1Box0611.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0611.orders model_relativeHlawka330Band1Box0611.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0611.caps j).Valid (541/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0610_0_valid
    · exact cap_relativeHlawka330Band1Box0611_1_valid
    · exact cap_relativeHlawka330Band1Box0611_2_valid
    · exact cap_relativeHlawka330Band1Box0611_3_valid
    · exact cap_relativeHlawka330Band1Box0611_4_valid
    · exact cap_relativeHlawka330Band1Box0610_1_valid
    · exact cap_relativeHlawka330Band1Box0610_2_valid
    · exact cap_relativeHlawka330Band1Box0610_3_valid
    · exact cap_relativeHlawka330Band1Box0610_4_valid
  have hExtra : model_relativeHlawka330Band1Box0611.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0611.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0611,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0611.signs i (model_relativeHlawka330Band1Box0611.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0611 p (541/160 : ℝ) (1083/320:ℚ) (1083/763:ℚ) supportGridRelative1083d320n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative1083d320n64,support_relativeHlawka330Band1Box0611,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0611 valid_relativeHlawka330Band1Box0611
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (541/160 : ℝ)≤p) (hb : p≤(1083/320 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,2,0],![2,1,0]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (278303423/226543750 : ℝ) (9809701431/4530875000 : ℝ) (720403/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band1Box0610 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band1Box0611 p ha hb X h he ht

#print axioms solution
