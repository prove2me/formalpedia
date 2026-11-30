-- Prove2me | solution 1 for Hlawka350.advB3Span14p19
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:17:59.574816+00:00
-- url     : https://prove2.me/submissions/bcba9b27-b2cd-414e-b228-20b0249a7b16

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLowerB3Span14N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10214737912714, 10214737912717), (10430702935443, 10430702935446), (10647883327935, 10647883327938),
  (10866267636318, 10866267636321), (11085844681995, 11085844681998), (11306603551125, 11306603551128), (11528533584646, 11528533584649),
  (11751624368814, 11751624368817), (11975865726218, 11975865726221), (12201247707246, 12201247707249), (12427760581968, 12427760581971),
  (12655394832411, 12655394832414), (12884141145209, 12884141145212), (13113990404599, 13113990404602), (13344933685738, 13344933685741),
  (13576962248335, 13576962248338), (13810067530572, 13810067530575), (14044241143292, 14044241143295), (14279474864451, 14279474864454),
  (14515760633810, 14515760633813), (14753090547861, 14753090547864), (14991456854962, 14991456854965), (15230851950688, 15230851950691),
  (15471268373367, 15471268373370), (15712698799809, 15712698799812), (15955136041202, 15955136041205), (16198573039180, 16198573039183),
  (16443002862043, 16443002862046), (16688418701129, 16688418701132), (16934813867332, 16934813867335), (17182181787744, 17182181787747),
  (17430516002438, 17430516002441), (17679810161363, 17679810161366), (17930058021361, 17930058021364), (18181253443295, 18181253443298),
  (18433390389274, 18433390389277), (18686462919995, 18686462919998), (18940465192163, 18940465192166), (19195391456016, 19195391456019),
  (19451236052931, 19451236052934), (19707993413114, 19707993413117), (19965658053374, 19965658053377), (20224224574969, 20224224574972),
  (20483687661528, 20483687661531), (20744042077039, 20744042077042), (21005282663909, 21005282663912), (21267404341089, 21267404341092),
  (21530402102252, 21530402102255), (21794271014038, 21794271014041), (22059006214353, 22059006214356), (22324602910725, 22324602910728),
  (22591056378704, 22591056378707), (22858361960321, 22858361960324), (23126515062591, 23126515062594), (23395511156064, 23395511156067),
  (23665345773413, 23665345773416), (23936014508078, 23936014508081), (24207513012937, 24207513012940), (24479836999028, 24479836999031),
  (24752982234299, 24752982234302), (25026944542403, 25026944542406), (25301719801522, 25301719801525), (25577303943229, 25577303943232),
  (25853692951377, 25853692951380)
]

def supportGridAdverse375BLowerB3Span14N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLowerB3Span14N64[i.val]!⟩

theorem supportGridValidAdverse375BLowerB3Span14N64 : supportGridAdverse375BLowerB3Span14N64.Valid (37/27:ℚ) (37/27:ℚ) := by
  decide +kernel


end HlawkaSchatten.MiddlePrimal

section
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (73/20 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2091327137817/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1420626673069/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12091327137817/10000000000000 : ℝ) ^ (73/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12091327137817/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(73/20:ℚ)) ⟨12091327137817, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6755976905443/5000000000000 : ℝ) ^ (73/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6755976905443/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(73/20:ℚ)) ⟨6755976905443, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (73/20 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(133029/100000:ℚ),(2002923/1000000:ℚ),(148017/200000:ℚ),(2091327137817/10000000000000:ℚ),(1420626673069/10000000000000:ℚ)⟩
private def cap_adv350B3Span14_59_0 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000037817/10000000000000:ℚ),(20913271/100000000:ℚ),(20913271/100000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_59_0_valid : cap_adv350B3Span14_59_0.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_59_0) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_59_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000037817/10000000000000:ℚ),(2122099/50000000:ℚ),(20913271/100000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_59_1_valid : cap_adv350B3Span14_59_1.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_59_1) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_59_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000021053/10000000000000:ℚ),(2122099/50000000:ℚ),(2122099/50000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_59_2_valid : cap_adv350B3Span14_59_2.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_59_2) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_59_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8333092737817/10000000000000:ℚ),(4697793/12500000:ℚ),(25141/625000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_59_3_valid : cap_adv350B3Span14_59_3.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_59_3) (p:=(73/20:ℚ)) (caps:=![⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_59_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(83330927391/100000000000:ℚ),(10045983/50000000:ℚ),(4697793/12500000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_59_4_valid : cap_adv350B3Span14_59_4.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_59_4) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_59_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(83330927391/100000000000:ℚ),(4697793/12500000:ℚ),(10045983/50000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_59_5_valid : cap_adv350B3Span14_59_5.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_59_5) (p:=(73/20:ℚ)) (caps:=![⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B3Span14_59 : ChartReplay 64 17 6 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB3Span14N64 (by decide) (37/27:ℚ) 77924306793691230787830164453275147061924655108398259594048596290544794320034019172207449822718994569255980388918397153368013777428476001390903324139798128125129486264338584910645211371944569846945523661353025643573987345440789363529790982014925185609575769521650686955996479173108665319293588068020916209865150151348319403107143868733046810461688641371507893002599802661373968341756168180452246202571683475127193493709919034895357817760028 j.val
  caps := ![cap_adv350B3Span14_59_0,cap_adv350B3Span14_59_1,cap_adv350B3Span14_59_2,cap_adv350B3Span14_59_3,cap_adv350B3Span14_59_4,cap_adv350B3Span14_59_5]
  extra := asRow 0 0

private def leaf_adv350B3Span14_59_0 : ReplayLeaf 17 6 := (decodeReplayLeaf 16 4307238930713095337961185693955870663379239862558842813810919668976610226090234995841386236691626567154586108081563228193625195106573627448471545612338295266842768616342531320746980705472978619989828052969552801299308725727046332649475609843515520 (-4960936401950739/1000000000000000:ℚ) true)
private def leaf_adv350B3Span14_59_1 : ReplayLeaf 17 6 := (decodeReplayLeaf 16 4119112572514647712353869154559032169657058424526175519305606276179553789568079692932009770955794990208512030733446230555760043595779020870040638510369094242322759095450117949227577912604806744665978107334680238305633347523808916547069337904005250 (-2372129351071603971/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_59_2 : ReplayLeaf 17 6 := (decodeReplayLeaf 16 3945934678468941501341202872061000995805719664085196557826957980579751854115000956854176045311207872492486731743084796470911060872500906257230608715223300903617951715181270485063801422905713725005127492153729844722451819419718216088777428756865154 (-2272399050257824971/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_59_3 : ReplayLeaf 17 6 := (decodeReplayLeaf 16 4079781627992413672417448498093597918734907396249592251282193642957903587342659034934073810571496896925955248981810564155882708269315786447967201023194884855112226738819565474338997851496508906352516250903978807791267929634412697360069685573800066 (-587369817773975373/125000000000000000:ℚ) true)

private def tree_adv350B3Span14_59 : ChartTree 17 6 :=
  .split 1 false
    (.split 2 true
      (.split 2 false
        (.leaf leaf_adv350B3Span14_59_0)
        (.leaf leaf_adv350B3Span14_59_1))
      (.leaf leaf_adv350B3Span14_59_2))
    (.leaf leaf_adv350B3Span14_59_3)

private theorem support_adv350B3Span14_59 : ∀ j, ((model_adv350B3Span14_59.support j).witness).Valid supportGridAdverse375BLowerB3Span14N64 (37/27:ℚ) := by
  decide +kernel

private theorem leaf_adv350B3Span14_59_0_valid : leaf_adv350B3Span14_59_0.Valid model_adv350B3Span14_59 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_59) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false false) leaf_adv350B3Span14_59_0 (by decide +kernel)
private theorem leaf_adv350B3Span14_59_1_valid : leaf_adv350B3Span14_59_1.Valid model_adv350B3Span14_59 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_59) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false true) leaf_adv350B3Span14_59_1 (by decide +kernel)
private theorem leaf_adv350B3Span14_59_2_valid : leaf_adv350B3Span14_59_2.Valid model_adv350B3Span14_59 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_59) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true) leaf_adv350B3Span14_59_2 (by decide +kernel)
private theorem leaf_adv350B3Span14_59_3_valid : leaf_adv350B3Span14_59_3.Valid model_adv350B3Span14_59 ((tailRatioRanges (1:ℚ)).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_59) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false true) leaf_adv350B3Span14_59_3 (by decide +kernel)

private theorem valid_adv350B3Span14_59 : tree_adv350B3Span14_59.Valid model_adv350B3Span14_59 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv350B3Span14_59_0_valid,leaf_adv350B3Span14_59_1_valid⟩,leaf_adv350B3Span14_59_2_valid⟩,leaf_adv350B3Span14_59_3_valid⟩

theorem middlePrimal_replay_adv350B3Span14_59 (p : ℝ) (hpa : (73/20 : ℝ)≤p) (hpb : p≤(37/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B3Span14_59.orders model_adv350B3Span14_59.signs := by
    simpa only [model_adv350B3Span14_59,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B3Span14_59.orders model_adv350B3Span14_59.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B3Span14_59.orders model_adv350B3Span14_59.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B3Span14_59.caps j).Valid (73/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B3Span14_59_0_valid
    · exact cap_adv350B3Span14_59_1_valid
    · exact cap_adv350B3Span14_59_2_valid
    · exact cap_adv350B3Span14_59_3_valid
    · exact cap_adv350B3Span14_59_4_valid
    · exact cap_adv350B3Span14_59_5_valid
  have hExtra : model_adv350B3Span14_59.extra.eval (chartPoint p X)≤model_adv350B3Span14_59.extra.bound := by
    simp only [model_adv350B3Span14_59,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B3Span14_59.signs i (model_adv350B3Span14_59.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B3Span14_59 p (73/20 : ℝ) (37/10:ℚ) (37/27:ℚ) supportGridAdverse375BLowerB3Span14N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB3Span14N64,support_adv350B3Span14_59,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B3Span14_59 valid_adv350B3Span14_59
private def cap_adv350B3Span14_60_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8333092737817/10000000000000:ℚ),(25141/625000:ℚ),(4697793/12500000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_60_2_valid : cap_adv350B3Span14_60_2.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_60_2) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B3Span14_60 : ChartReplay 64 21 6 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB3Span14N64 (by decide) (37/27:ℚ) 2723298338870966357602057056329402799774461117297024162789025707102190440285725261187520699241068177257922084033366595743441346184608163827431128598768640148347405758572789982301962154116761294138948955670343549433731788898286899836923044818130361755587798159992623755354754467166606569666435694219052257898737519865923607802220653761380050410573467674409676487834828487923970957772180329918683817654914273888247855555566351608483438377198276761117802386857430792340977380309420268950831131966432470263219769849999350276377395820538766901731047 j.val
  caps := ![cap_adv350B3Span14_59_0,cap_adv350B3Span14_59_2,cap_adv350B3Span14_60_2,cap_adv350B3Span14_59_5,cap_adv350B3Span14_59_3,cap_adv350B3Span14_59_4]
  extra := asRow 0 0

private def leaf_adv350B3Span14_60_0 : ReplayLeaf 21 6 := (decodeReplayLeaf 16 4317464773643749204511636393688589287650618016927569683514704914531073024582485932547070145050655737801076496359649842479099453295297091741716937482149845849311914172465958247279048096178568926530636159882307553838555075428346065555778069260189826 (-2486357121673620261/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_60_1 : ReplayLeaf 21 6 := (decodeReplayLeaf 16 4021374822571211063244166598961408593480644845805663690747545336251082144599822215513907001185348425960184309279570989970772868157297810765946422525286779867150389208108596776645529416042021859159843620487463080255584626095721679792790004010061952 (-9046264661039234913/1953125000000000000:ℚ) true)
private def leaf_adv350B3Span14_60_2 : ReplayLeaf 21 6 := (decodeReplayLeaf 16 4113862813495323857807429153679503130396432131904076859571146004330709348234071189644098632146549062341312989392201166407650903535237554518488188882940268266193834289726675432019163039318781760661958331018109743822378498395639714057142742150807680 (-2369106088429092597/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_60_3 : ReplayLeaf 21 6 := (decodeReplayLeaf 16 4165598635133469168756358305501605239675833751029015330525069253263974128859323876154046086543851574215913422886101545677054583679637535001961395184440413509123371047398051650412911386596105956619339836444147992052618157991987388415841422212763776 (-2398899876203692521/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_60_4 : ReplayLeaf 21 6 := (decodeReplayLeaf 16 4262409348742215996258537997033977340887187882175823365927590110639820905001981519209361742073859672687554682517016285712431403866859970529468975386978672231256609569472515159411752068268558721923059349310524729761679556771618204114368735569883266 (-1227325802821589463/250000000000000000:ℚ) true)

private def tree_adv350B3Span14_60 : ChartTree 21 6 :=
  .split 2 true
    (.split 2 false
      (.split 1 false
        (.split 1 true
          (.leaf leaf_adv350B3Span14_60_0)
          (.leaf leaf_adv350B3Span14_60_1))
        (.leaf leaf_adv350B3Span14_60_2))
      (.leaf leaf_adv350B3Span14_60_3))
    (.leaf leaf_adv350B3Span14_60_4)

private theorem support_adv350B3Span14_60 : ∀ j, ((model_adv350B3Span14_60.support j).witness).Valid supportGridAdverse375BLowerB3Span14N64 (37/27:ℚ) := by
  decide +kernel

private theorem leaf_adv350B3Span14_60_0_valid : leaf_adv350B3Span14_60_0.Valid model_adv350B3Span14_60 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_60) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 1 true false) leaf_adv350B3Span14_60_0 (by decide +kernel)
private theorem leaf_adv350B3Span14_60_1_valid : leaf_adv350B3Span14_60_1.Valid model_adv350B3Span14_60 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_60) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 1 true true) leaf_adv350B3Span14_60_1 (by decide +kernel)
private theorem leaf_adv350B3Span14_60_2_valid : leaf_adv350B3Span14_60_2.Valid model_adv350B3Span14_60 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_60) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 1 false true) leaf_adv350B3Span14_60_2 (by decide +kernel)
private theorem leaf_adv350B3Span14_60_3_valid : leaf_adv350B3Span14_60_3.Valid model_adv350B3Span14_60 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_60) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) leaf_adv350B3Span14_60_3 (by decide +kernel)
private theorem leaf_adv350B3Span14_60_4_valid : leaf_adv350B3Span14_60_4.Valid model_adv350B3Span14_60 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_60) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv350B3Span14_60_4 (by decide +kernel)

private theorem valid_adv350B3Span14_60 : tree_adv350B3Span14_60.Valid model_adv350B3Span14_60 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350B3Span14_60_0_valid,leaf_adv350B3Span14_60_1_valid⟩,leaf_adv350B3Span14_60_2_valid⟩,leaf_adv350B3Span14_60_3_valid⟩,leaf_adv350B3Span14_60_4_valid⟩

theorem middlePrimal_replay_adv350B3Span14_60 (p : ℝ) (hpa : (73/20 : ℝ)≤p) (hpb : p≤(37/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B3Span14_60.orders model_adv350B3Span14_60.signs := by
    simpa only [model_adv350B3Span14_60,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B3Span14_60.orders model_adv350B3Span14_60.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B3Span14_60.orders model_adv350B3Span14_60.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B3Span14_60.caps j).Valid (73/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B3Span14_59_0_valid
    · exact cap_adv350B3Span14_59_2_valid
    · exact cap_adv350B3Span14_60_2_valid
    · exact cap_adv350B3Span14_59_5_valid
    · exact cap_adv350B3Span14_59_3_valid
    · exact cap_adv350B3Span14_59_4_valid
  have hExtra : model_adv350B3Span14_60.extra.eval (chartPoint p X)≤model_adv350B3Span14_60.extra.bound := by
    simp only [model_adv350B3Span14_60,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B3Span14_60.signs i (model_adv350B3Span14_60.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B3Span14_60 p (73/20 : ℝ) (37/10:ℚ) (37/27:ℚ) supportGridAdverse375BLowerB3Span14N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB3Span14N64,support_adv350B3Span14_60,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B3Span14_60 valid_adv350B3Span14_60

private def model_adv350B3Span14_61 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB3Span14N64 (by decide) (37/27:ℚ) 249941597326127580994148657850317414668114614083654511583128467452026914449692 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350B3Span14_61_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 4293921238887026035285246144065378826818622971925549643021147007512186913731726817393320765419062142301469880079707258590429484197704480026099369910427808274121721418472578560004638528302666305431510916153134512154125606322365999218099908238077986 (-9891194979092817/2000000000000000:ℚ) true)

private def tree_adv350B3Span14_61 : ChartTree 3 0 :=
  .leaf leaf_adv350B3Span14_61_0

private theorem support_adv350B3Span14_61 : ∀ j, ((model_adv350B3Span14_61.support j).witness).Valid supportGridAdverse375BLowerB3Span14N64 (37/27:ℚ) := by
  decide +kernel

private theorem leaf_adv350B3Span14_61_0_valid : leaf_adv350B3Span14_61_0.Valid model_adv350B3Span14_61 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_61) (R:=tailRatioRanges (1:ℚ)) leaf_adv350B3Span14_61_0 (by decide +kernel)

private theorem valid_adv350B3Span14_61 : tree_adv350B3Span14_61.Valid model_adv350B3Span14_61 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350B3Span14_61_0_valid

theorem middlePrimal_replay_adv350B3Span14_61 (p : ℝ) (hpa : (73/20 : ℝ)≤p) (hpb : p≤(37/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B3Span14_61.orders model_adv350B3Span14_61.signs := by
    simpa only [model_adv350B3Span14_61,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B3Span14_61.orders model_adv350B3Span14_61.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B3Span14_61.orders model_adv350B3Span14_61.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B3Span14_61.caps j).Valid (73/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350B3Span14_61.extra.eval (chartPoint p X)≤model_adv350B3Span14_61.extra.bound := by
    simp only [model_adv350B3Span14_61,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B3Span14_61.signs i (model_adv350B3Span14_61.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B3Span14_61 p (73/20 : ℝ) (37/10:ℚ) (37/27:ℚ) supportGridAdverse375BLowerB3Span14N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB3Span14N64,support_adv350B3Span14_61,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B3Span14_61 valid_adv350B3Span14_61

private def model_adv350B3Span14_62 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB3Span14N64 (by decide) (37/27:ℚ) 249941597326127580994148657850317414668114614083654511583128467452026914449692 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350B3Span14_62_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 13 46477324516536635803295895695156909319495634067179471750443079765454909584300594560550885731299730732127093373518762062996124504582089244630585221350653786378998023195084026876195551449602814183002112 (-621610048678683609/125000000000000000:ℚ) true)

private def tree_adv350B3Span14_62 : ChartTree 3 0 :=
  .leaf leaf_adv350B3Span14_62_0

private theorem support_adv350B3Span14_62 : ∀ j, ((model_adv350B3Span14_62.support j).witness).Valid supportGridAdverse375BLowerB3Span14N64 (37/27:ℚ) := by
  decide +kernel

private theorem leaf_adv350B3Span14_62_0_valid : leaf_adv350B3Span14_62_0.Valid model_adv350B3Span14_62 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_62) (R:=tailRatioRanges (1:ℚ)) leaf_adv350B3Span14_62_0 (by decide +kernel)

private theorem valid_adv350B3Span14_62 : tree_adv350B3Span14_62.Valid model_adv350B3Span14_62 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350B3Span14_62_0_valid

theorem middlePrimal_replay_adv350B3Span14_62 (p : ℝ) (hpa : (73/20 : ℝ)≤p) (hpb : p≤(37/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B3Span14_62.orders model_adv350B3Span14_62.signs := by
    simpa only [model_adv350B3Span14_62,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B3Span14_62.orders model_adv350B3Span14_62.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B3Span14_62.orders model_adv350B3Span14_62.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B3Span14_62.caps j).Valid (73/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350B3Span14_62.extra.eval (chartPoint p X)≤model_adv350B3Span14_62.extra.bound := by
    simp only [model_adv350B3Span14_62,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B3Span14_62.signs i (model_adv350B3Span14_62.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B3Span14_62 p (73/20 : ℝ) (37/10:ℚ) (37/27:ℚ) supportGridAdverse375BLowerB3Span14N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB3Span14N64,support_adv350B3Span14_62,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B3Span14_62 valid_adv350B3Span14_62
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (73/20 : ℝ)≤p) (hb : p≤(37/10 : ℝ))
    (i : Fin 4) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 4 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 4 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,false,false],![true,true,false]],![![true,true,true],![false,false,false],![true,false,false]],![![true,true,true],![false,false,false],![false,true,false]],![![true,true,true],![false,false,false],![false,false,false]]]
    OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B3Span14_59 p ha hb X h
  · exact middlePrimal_replay_adv350B3Span14_60 p ha hb X h
  · exact middlePrimal_replay_adv350B3Span14_61 p ha hb X h
  · exact middlePrimal_replay_adv350B3Span14_62 p ha hb X h

#print axioms solution
