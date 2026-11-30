-- Prove2me | solution 1 for Hlawka350.advB3Span14p17
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:19:06.72889+00:00
-- url     : https://prove2.me/submissions/9237c6b0-6804-46d3-a41c-d4ca30efbdbe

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
private def cap_adv350B3Span14_45_0 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000037817/10000000000000:ℚ),(20913271/100000000:ℚ),(20913271/100000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_45_0_valid : cap_adv350B3Span14_45_0.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_45_0) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_45_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000021053/10000000000000:ℚ),(2122099/50000000:ℚ),(27753/4000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_45_1_valid : cap_adv350B3Span14_45_1.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_45_1) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(31728609233/5000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31728609233/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_45_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000005423/5000000000000:ℚ),(27753/4000000:ℚ),(27753/4000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_45_2_valid : cap_adv350B3Span14_45_2.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_45_2) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(31728609233/5000000000000:ℚ)⟩,⟨(31728609233/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31728609233/5000000000000:ℚ),(31728609233/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_45_3 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9822481371053/10000000000000:ℚ),(7794571/100000000:ℚ),(21583/3125000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_45_3_valid : cap_adv350B3Span14_45_3.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_45_3) (p:=(73/20:ℚ)) (caps:=![⟨(31728609233/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31728609233/5000000000000:ℚ),(31728609233/5000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31728609233/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_45_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9822481385481/10000000000000:ℚ),(1056369/25000000:ℚ),(7794571/100000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_45_4_valid : cap_adv350B3Span14_45_4.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_45_4) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(31728609233/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31728609233/5000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_45_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000021053/10000000000000:ℚ),(2122099/50000000:ℚ),(2122099/50000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_45_5_valid : cap_adv350B3Span14_45_5.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_45_5) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_45_6 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8333092737817/10000000000000:ℚ),(25141/625000:ℚ),(4697793/12500000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_45_6_valid : cap_adv350B3Span14_45_6.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_45_6) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_45_7 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000037817/10000000000000:ℚ),(2122099/50000000:ℚ),(20913271/100000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_45_7_valid : cap_adv350B3Span14_45_7.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_45_7) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_45_8 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8333092737817/10000000000000:ℚ),(4697793/12500000:ℚ),(25141/625000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_45_8_valid : cap_adv350B3Span14_45_8.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_45_8) (p:=(73/20:ℚ)) (caps:=![⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_45_9 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6797200600637/10000000000000:ℚ),(36161373/100000000:ℚ),(36161373/100000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_45_9_valid : cap_adv350B3Span14_45_9.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_45_9) (p:=(73/20:ℚ)) (caps:=![⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_45_10 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(83330927391/100000000000:ℚ),(4697793/12500000:ℚ),(10045983/50000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_45_10_valid : cap_adv350B3Span14_45_10.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_45_10) (p:=(73/20:ℚ)) (caps:=![⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B3Span14_45 : ChartReplay 64 83 11 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB3Span14N64 (by decide) (37/27:ℚ) 804504464066082110117816859260946368536303050508782171925217076433989378910119857020815003568096731507842813159092431442851128585957710798134065853598812261771530159597950592798511357570957583168551552586345611382800140885292375920721424521289738803646372260894461841424233500993509419434704050242793431165540011175719454828989790217219663468928630803213373319693319620029814358806888888705640250198130549207337376808870028940577038034144146829493007859648680614427738964612857978395326398276230532677162899585097410148030489075791750238499798651595365695064111476187655492236333260819900630027221922488536815530686380109206207517596762191620498936632419210180505990875370682606613019574143622324893445555394699934653161491468241371081052196358472726110924088290597068276181700814674731505830944620938856576832622233115453371156938555908254296915910363221686817052253100771510487550737299830742229400242776872973168784116367621648822946005502001553135855221068144720965704565349240429250761217971489406380236964000169851922696997656852239754864590908281767161060948443358182309233068902212685296894486270247267919005201327278700035976137935242908414353154131613552070828402893833972884304337257987848371030899491700059075181110221352602297281526105876604847750164924814308454003466375163593379525852529202831211087632297623873595796571730959606824146353128857285522351762194194556849856450560797616100944430179778802978804685403565130794078458887500270674808570081069401556308458260520407145778817939399176388978954225591873748304289691499439708271106379543410013093554333237414828238655436747402203269866565384176522349530968209811048197683161289811671561024233946484275967002752004282500931625804146001984392988584010409755743679524293931055429193941676937243483392157032397236819005967755390293873580883055051403778996888147586698809762452833504495300633174243877313365893413866300126881156656121529404446794400540143440255024576907089091362075822230631048932123876649268229043626513985669044347872395169120978711417176991425725040331246887945111345042225697024078803783000035710099285186698296674770884574213402877617710395235421777454854397669 j.val
  caps := ![cap_adv350B3Span14_45_0,cap_adv350B3Span14_45_1,cap_adv350B3Span14_45_2,cap_adv350B3Span14_45_3,cap_adv350B3Span14_45_4,cap_adv350B3Span14_45_5,cap_adv350B3Span14_45_6,cap_adv350B3Span14_45_7,cap_adv350B3Span14_45_8,cap_adv350B3Span14_45_9,cap_adv350B3Span14_45_10]
  extra := asRow 0 0

private def leaf_adv350B3Span14_45_0 : ReplayLeaf 83 11 := (decodeReplayLeaf 16 4323483177608051579721788782251737438598257865068465887316515197263728678803182451757114180226795902514757291393091747567537941541014832888166139251226737847766504697225437721936675296435670381124717204241499744828324748769436785794304323701608704 (-2489822985917719700049/500000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_45_1 : ReplayLeaf 83 11 := (decodeReplayLeaf 16 4303050193443471497047521712883660594871078907379491423876340992401821566033062912218718963665111375629848348306905575156066186270611861076462752213094567635154236914438243096521634001501210909783075342063836450459655573600564400559982033723613314 (-1239027984599323629/250000000000000000:ℚ) true)
private def leaf_adv350B3Span14_45_2 : ReplayLeaf 83 11 := (decodeReplayLeaf 16 4285671941297091730953188345971738492013111816265312806902395085556201145026572397383493790297173016305814854592941302948514080660033264183680338374333800948112166351342222611893670078915291729108844177883122875488242823622309097233472241835163776 (-2468048133737384247/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_45_3 : ReplayLeaf 83 11 := (decodeReplayLeaf 16 4297248239478924927700822662071234590365539771640623180956524768318069819480531473139429047312863667111961727309477194890963547145823962774285437415266312724646843859919675203397299828034291278099210062711344641092748186847107690784854031315419266 (-154669672606189359/31250000000000000:ℚ) true)
private def leaf_adv350B3Span14_45_4 : ReplayLeaf 83 11 := (decodeReplayLeaf 16 4128416093605191890656856634054972137842257884289440239335860751608905182590731135572161046405861639913592445804802196552122566933380700788852644207158664862217374167644974133388505149222730845251296564725938628918434291155011435406193563230601346 (-1188743539837529109/250000000000000000:ℚ) true)
private def leaf_adv350B3Span14_45_5 : ReplayLeaf 83 11 := (decodeReplayLeaf 16 4246750011738293850536882577066893856733550231325061181326181011158741012995118777118567469242417401957466298494590284500746185949188123748208341902063695051390752316491240729551941984291680584836044083429167554483879887248030589058591834557636738 (-152852100287386323/31250000000000000:ℚ) true)
private def leaf_adv350B3Span14_45_6 : ReplayLeaf 83 11 := (decodeReplayLeaf 16 4259756572969047407494386805302483949776972988544506635823898983604154935834337362541652942799451985793850276821799211576294383391881552593835823075261642681283534252357418129096806396041134236625438156696067723396363859862313217009545974791639168 (-613280976707707473/125000000000000000:ℚ) true)
private def leaf_adv350B3Span14_45_7 : ReplayLeaf 83 11 := (decodeReplayLeaf 16 4013489088049457713077018329888851715247454566157738371277348407193673868134407805918807495051204012943181497036138101158740027839249213304564386080748060656781321065072841621548578576874084349388675339609570786230912561244162091954241770491511305 (-37385502464230771851/7812500000000000000:ℚ) true)
private def leaf_adv350B3Span14_45_8 : ReplayLeaf 83 11 := (decodeReplayLeaf 16 3693473076985970330798075904515195794180225829568512984186344501980996666699064941322469414755369595141264287403879976373164810053487681983842833692278674518623438239819216058112494577580470461565137874949727153695981964992550755148287307061690889 (-2385317672397991929/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_45_9 : ReplayLeaf 83 11 := (decodeReplayLeaf 16 4290789538186602070473191114538716226336625550415902245338351667808201158888713121488553406534703365345915967042070660035693488230247641969416311979491180476934703078445160983880989197423125151694261327270581657933105844731989037869914516598075648 (-124155625588479284631/25000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_45_10 : ReplayLeaf 83 11 := (decodeReplayLeaf 16 4035921408619714841363201046882094293412727439141958889224111859972403697378577691641414142939581667056634812183023405197451576154719927943793071599249373617300345719342339926283170390656512503655571896343055256945545912989848886862952474173689986 (-120242399654826747/25000000000000000:ℚ) true)
private def leaf_adv350B3Span14_45_11 : ReplayLeaf 83 11 := (decodeReplayLeaf 16 3714255246312609334131321230650644785765744802391274743987491123300490664692464355447325225802680407823031356145839231344629639199482701585088937262628229855277709599411373840937593721830556192490443464933107194957672191996316370548301430594084994 (-299175264143864523/62500000000000000:ℚ) true)
private def leaf_adv350B3Span14_45_12 : ReplayLeaf 83 11 := (decodeReplayLeaf 16 3745890390536701750331032429287537756197626911044786190618811865364269852446412130673086586148254288063891825586289050836395384273165594727660812847470353169865694896832712365517289080994724274384935987219097335519721515314594401574995142451249287 (-49654299729517401/10000000000000000:ℚ) true)
private def leaf_adv350B3Span14_45_13 : ReplayLeaf 83 11 := (decodeReplayLeaf 16 3052843303830793932344150498433361319207191051813537695814298207564952066480588928658833988035219399659359717874475241114135333981596124121671606065251566495571007366261458119436713893403999829788030099996632929265541737956729813363874902599643657 (-15320222483480554311/3125000000000000000:ℚ) true)
private def leaf_adv350B3Span14_45_14 : ReplayLeaf 83 11 := (decodeReplayLeaf 16 2483744368988089433054265507755760650987377893332164895499917431800928293839734923567606054791919289113817930570837270899819260825515127379560591382594466809759362545207834277071844894799289101568410858613927731387400944200129470301188554838540809 (-611649021645654182007/125000000000000000000:ℚ) true)

private def tree_adv350B3Span14_45 : ChartTree 83 11 :=
  .split 2 false
    (.split 1 false
      (.split 2 true
        (.split 1 true
          (.split 2 true
            (.split 1 true
              (.split 2 false
                (.leaf leaf_adv350B3Span14_45_0)
                (.leaf leaf_adv350B3Span14_45_1))
              (.leaf leaf_adv350B3Span14_45_2))
            (.leaf leaf_adv350B3Span14_45_3))
          (.leaf leaf_adv350B3Span14_45_4))
        (.leaf leaf_adv350B3Span14_45_5))
      (.split 1 true
        (.leaf leaf_adv350B3Span14_45_6)
        (.split 2 true
          (.leaf leaf_adv350B3Span14_45_7)
          (.leaf leaf_adv350B3Span14_45_8))))
    (.split 1 false
      (.split 2 true
        (.leaf leaf_adv350B3Span14_45_9)
        (.split 1 true
          (.leaf leaf_adv350B3Span14_45_10)
          (.leaf leaf_adv350B3Span14_45_11)))
      (.split 1 true
        (.leaf leaf_adv350B3Span14_45_12)
        (.split 2 true
          (.leaf leaf_adv350B3Span14_45_13)
          (.leaf leaf_adv350B3Span14_45_14))))

private theorem support_adv350B3Span14_45 : ∀ j, ((model_adv350B3Span14_45.support j).witness).Valid supportGridAdverse375BLowerB3Span14N64 (37/27:ℚ) := by
  decide +kernel

private theorem leaf_adv350B3Span14_45_0_valid : leaf_adv350B3Span14_45_0.Valid model_adv350B3Span14_45 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_45) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 2 false false) leaf_adv350B3Span14_45_0 (by decide +kernel)
private theorem leaf_adv350B3Span14_45_1_valid : leaf_adv350B3Span14_45_1.Valid model_adv350B3Span14_45 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_45) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_adv350B3Span14_45_1 (by decide +kernel)
private theorem leaf_adv350B3Span14_45_2_valid : leaf_adv350B3Span14_45_2.Valid model_adv350B3Span14_45 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_45) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 true false).bisect 1 true true) leaf_adv350B3Span14_45_2 (by decide +kernel)
private theorem leaf_adv350B3Span14_45_3_valid : leaf_adv350B3Span14_45_3.Valid model_adv350B3Span14_45 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_45) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 true true) leaf_adv350B3Span14_45_3 (by decide +kernel)
private theorem leaf_adv350B3Span14_45_4_valid : leaf_adv350B3Span14_45_4.Valid model_adv350B3Span14_45 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_45) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true true) leaf_adv350B3Span14_45_4 (by decide +kernel)
private theorem leaf_adv350B3Span14_45_5_valid : leaf_adv350B3Span14_45_5.Valid model_adv350B3Span14_45 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_45) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_adv350B3Span14_45_5 (by decide +kernel)
private theorem leaf_adv350B3Span14_45_6_valid : leaf_adv350B3Span14_45_6.Valid model_adv350B3Span14_45 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_45) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) leaf_adv350B3Span14_45_6 (by decide +kernel)
private theorem leaf_adv350B3Span14_45_7_valid : leaf_adv350B3Span14_45_7.Valid model_adv350B3Span14_45 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_45) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false) leaf_adv350B3Span14_45_7 (by decide +kernel)
private theorem leaf_adv350B3Span14_45_8_valid : leaf_adv350B3Span14_45_8.Valid model_adv350B3Span14_45 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_45) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) leaf_adv350B3Span14_45_8 (by decide +kernel)
private theorem leaf_adv350B3Span14_45_9_valid : leaf_adv350B3Span14_45_9.Valid model_adv350B3Span14_45 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_45) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false) leaf_adv350B3Span14_45_9 (by decide +kernel)
private theorem leaf_adv350B3Span14_45_10_valid : leaf_adv350B3Span14_45_10.Valid model_adv350B3Span14_45 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_45) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true false) leaf_adv350B3Span14_45_10 (by decide +kernel)
private theorem leaf_adv350B3Span14_45_11_valid : leaf_adv350B3Span14_45_11.Valid model_adv350B3Span14_45 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_45) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true true) leaf_adv350B3Span14_45_11 (by decide +kernel)
private theorem leaf_adv350B3Span14_45_12_valid : leaf_adv350B3Span14_45_12.Valid model_adv350B3Span14_45 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_45) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true false) leaf_adv350B3Span14_45_12 (by decide +kernel)
private theorem leaf_adv350B3Span14_45_13_valid : leaf_adv350B3Span14_45_13.Valid model_adv350B3Span14_45 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_45) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false) leaf_adv350B3Span14_45_13 (by decide +kernel)
private theorem leaf_adv350B3Span14_45_14_valid : leaf_adv350B3Span14_45_14.Valid model_adv350B3Span14_45 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_45) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true) leaf_adv350B3Span14_45_14 (by decide +kernel)

private theorem valid_adv350B3Span14_45 : tree_adv350B3Span14_45.Valid model_adv350B3Span14_45 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_adv350B3Span14_45_0_valid,leaf_adv350B3Span14_45_1_valid⟩,leaf_adv350B3Span14_45_2_valid⟩,leaf_adv350B3Span14_45_3_valid⟩,leaf_adv350B3Span14_45_4_valid⟩,leaf_adv350B3Span14_45_5_valid⟩,⟨leaf_adv350B3Span14_45_6_valid,⟨leaf_adv350B3Span14_45_7_valid,leaf_adv350B3Span14_45_8_valid⟩⟩⟩,⟨⟨leaf_adv350B3Span14_45_9_valid,⟨leaf_adv350B3Span14_45_10_valid,leaf_adv350B3Span14_45_11_valid⟩⟩,⟨leaf_adv350B3Span14_45_12_valid,⟨leaf_adv350B3Span14_45_13_valid,leaf_adv350B3Span14_45_14_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350B3Span14_45 (p : ℝ) (hpa : (73/20 : ℝ)≤p) (hpb : p≤(37/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B3Span14_45.orders model_adv350B3Span14_45.signs := by
    simpa only [model_adv350B3Span14_45,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B3Span14_45.orders model_adv350B3Span14_45.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B3Span14_45.orders model_adv350B3Span14_45.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B3Span14_45.caps j).Valid (73/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B3Span14_45_0_valid
    · exact cap_adv350B3Span14_45_1_valid
    · exact cap_adv350B3Span14_45_2_valid
    · exact cap_adv350B3Span14_45_3_valid
    · exact cap_adv350B3Span14_45_4_valid
    · exact cap_adv350B3Span14_45_5_valid
    · exact cap_adv350B3Span14_45_6_valid
    · exact cap_adv350B3Span14_45_7_valid
    · exact cap_adv350B3Span14_45_8_valid
    · exact cap_adv350B3Span14_45_9_valid
    · exact cap_adv350B3Span14_45_10_valid
  have hExtra : model_adv350B3Span14_45.extra.eval (chartPoint p X)≤model_adv350B3Span14_45.extra.bound := by
    simp only [model_adv350B3Span14_45,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B3Span14_45.signs i (model_adv350B3Span14_45.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B3Span14_45 p (73/20 : ℝ) (37/10:ℚ) (37/27:ℚ) supportGridAdverse375BLowerB3Span14N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB3Span14N64,support_adv350B3Span14_45,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B3Span14_45 valid_adv350B3Span14_45
private def cap_adv350B3Span14_46_7 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000037817/10000000000000:ℚ),(20913271/100000000:ℚ),(2122099/50000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_46_7_valid : cap_adv350B3Span14_46_7.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_46_7) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_46_9 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(83330927391/100000000000:ℚ),(10045983/50000000:ℚ),(4697793/12500000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_46_9_valid : cap_adv350B3Span14_46_9.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_46_9) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B3Span14_46 : ChartReplay 64 40 10 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB3Span14N64 (by decide) (37/27:ℚ) 653568040513621381438895806077778317465375170253736485017224196944430903223693669277539000680085373395421699722249651174192300083361320455543907205254509226627959924671247229850322287930431269429952265551140141658327310038658072179087083284278669952312997957626769849957469776649835780518909471796037543891012428377146375476879639480559211845671943751627325099213583847228596199025902835768723622844456673851029924451891923743564643882008952396384823340731067205499442151785713507834734126858584526578912362625313659936742480293254539316973357783118433752497091731123989999259957358032310328789054182791575245210949208533304941393222075990560431387484507312444185559307349574587551352369962936779038921764100539312811103037150593246755798151656082860367999797715813708491075716570295554339617503589199571739135975674173652275005966077297379998055318731076480807640533344202073893804625313414943040407149209223180332376542251297841478214491672204286566854845132483092462363371973896680212044455612260672722972738376626898191733784663748 j.val
  caps := ![cap_adv350B3Span14_45_7,cap_adv350B3Span14_45_1,cap_adv350B3Span14_45_5,cap_adv350B3Span14_45_4,cap_adv350B3Span14_45_10,cap_adv350B3Span14_45_6,cap_adv350B3Span14_45_8,cap_adv350B3Span14_46_7,cap_adv350B3Span14_45_0,cap_adv350B3Span14_46_9]
  extra := asRow 0 0

private def leaf_adv350B3Span14_46_0 : ReplayLeaf 40 10 := (decodeReplayLeaf 16 4323278110117309234744836806909173299067680635447423910167087085871336721847075531780614882769759659571360797867834553402840345445620692030587535552419146166934041458832852835544903691803978135345439821518420540351804102523512898065832390370193538 (-1244852446980736989/250000000000000000:ℚ) true)
private def leaf_adv350B3Span14_46_1 : ReplayLeaf 40 10 := (decodeReplayLeaf 16 4269561705864078210648768153656061016222645019501524889680543448331450005123305411338868015166542435157551360281914922100799983279334246754666830919849614600418175938233815198362080625433882014290488036690792432201802024723768259487563168130912386 (-1229385255388319637/250000000000000000:ℚ) true)
private def leaf_adv350B3Span14_46_2 : ReplayLeaf 40 10 := (decodeReplayLeaf 16 3811355679939078810445594091465926833463533500897420887669428126351303342829187601368857673146025176150027827870297242866771412364724887392456469215090952764523236642124700629021802744068276300760362474481043949402187634427768246308818972015575168 (-2194897216584946611/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_46_3 : ReplayLeaf 40 10 := (decodeReplayLeaf 16 4073474702169232551690121605897126735180053451790562122258230144852452276741550402738928467004213919880265204214540723300331418540822937348295793687287691015096623188269607849637504074466237278323258589857964664089525141433934366290566334728659078 (-46916945036781621/10000000000000000:ℚ) true)
private def leaf_adv350B3Span14_46_4 : ReplayLeaf 40 10 := (decodeReplayLeaf 16 4264285847819512727918036655000754755739386048448368041402448635949197156572839822719754044526157525469370525657278879994237312799481383968224407904044465487028985132062101198112780368567795875472252270622775513487460330661710807243378883029402112 (-613933062712486881/125000000000000000:ℚ) true)
private def leaf_adv350B3Span14_46_5 : ReplayLeaf 40 10 := (decodeReplayLeaf 16 4316083426731957004073096605419066501455307928033039915429870377773173085723833391294406466180253694920083656522215671336210830182820276119371278017791095851902067173602290937725382387481939781566124856013688143496886542751726821224866205137510532 (-621390401314605081/125000000000000000:ℚ) true)
private def leaf_adv350B3Span14_46_6 : ReplayLeaf 40 10 := (decodeReplayLeaf 16 4162021818422719232635552761992885324783347598592012002618569922185820381899955643151775107934178629991915348804951780593313013685016300805399340723352403705439572725181047840669665579806797666124276307596956966176185867443455959164482141773975680 (-479368013548467351/100000000000000000:ℚ) true)

private def tree_adv350B3Span14_46 : ChartTree 40 10 :=
  .split 2 true
    (.split 1 false
      (.split 2 false
        (.split 1 true
          (.split 0 false
            (.split 1 true
              (.leaf leaf_adv350B3Span14_46_0)
              (.leaf leaf_adv350B3Span14_46_1))
            (.leaf leaf_adv350B3Span14_46_2))
          (.leaf leaf_adv350B3Span14_46_3))
        (.leaf leaf_adv350B3Span14_46_4))
      (.leaf leaf_adv350B3Span14_46_5))
    (.leaf leaf_adv350B3Span14_46_6)

private theorem support_adv350B3Span14_46 : ∀ j, ((model_adv350B3Span14_46.support j).witness).Valid supportGridAdverse375BLowerB3Span14N64 (37/27:ℚ) := by
  decide +kernel

private theorem leaf_adv350B3Span14_46_0_valid : leaf_adv350B3Span14_46_0.Valid model_adv350B3Span14_46 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_46) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 true false) leaf_adv350B3Span14_46_0 (by decide +kernel)
private theorem leaf_adv350B3Span14_46_1_valid : leaf_adv350B3Span14_46_1.Valid model_adv350B3Span14_46 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_46) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 true true) leaf_adv350B3Span14_46_1 (by decide +kernel)
private theorem leaf_adv350B3Span14_46_2_valid : leaf_adv350B3Span14_46_2.Valid model_adv350B3Span14_46 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_46) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true) leaf_adv350B3Span14_46_2 (by decide +kernel)
private theorem leaf_adv350B3Span14_46_3_valid : leaf_adv350B3Span14_46_3.Valid model_adv350B3Span14_46 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_46) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_adv350B3Span14_46_3 (by decide +kernel)
private theorem leaf_adv350B3Span14_46_4_valid : leaf_adv350B3Span14_46_4.Valid model_adv350B3Span14_46 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_46) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_adv350B3Span14_46_4 (by decide +kernel)
private theorem leaf_adv350B3Span14_46_5_valid : leaf_adv350B3Span14_46_5.Valid model_adv350B3Span14_46 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_46) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true) leaf_adv350B3Span14_46_5 (by decide +kernel)
private theorem leaf_adv350B3Span14_46_6_valid : leaf_adv350B3Span14_46_6.Valid model_adv350B3Span14_46 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_46) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv350B3Span14_46_6 (by decide +kernel)

private theorem valid_adv350B3Span14_46 : tree_adv350B3Span14_46.Valid model_adv350B3Span14_46 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_adv350B3Span14_46_0_valid,leaf_adv350B3Span14_46_1_valid⟩,leaf_adv350B3Span14_46_2_valid⟩,leaf_adv350B3Span14_46_3_valid⟩,leaf_adv350B3Span14_46_4_valid⟩,leaf_adv350B3Span14_46_5_valid⟩,leaf_adv350B3Span14_46_6_valid⟩

theorem middlePrimal_replay_adv350B3Span14_46 (p : ℝ) (hpa : (73/20 : ℝ)≤p) (hpb : p≤(37/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B3Span14_46.orders model_adv350B3Span14_46.signs := by
    simpa only [model_adv350B3Span14_46,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B3Span14_46.orders model_adv350B3Span14_46.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B3Span14_46.orders model_adv350B3Span14_46.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B3Span14_46.caps j).Valid (73/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B3Span14_45_7_valid
    · exact cap_adv350B3Span14_45_1_valid
    · exact cap_adv350B3Span14_45_5_valid
    · exact cap_adv350B3Span14_45_4_valid
    · exact cap_adv350B3Span14_45_10_valid
    · exact cap_adv350B3Span14_45_6_valid
    · exact cap_adv350B3Span14_45_8_valid
    · exact cap_adv350B3Span14_46_7_valid
    · exact cap_adv350B3Span14_45_0_valid
    · exact cap_adv350B3Span14_46_9_valid
  have hExtra : model_adv350B3Span14_46.extra.eval (chartPoint p X)≤model_adv350B3Span14_46.extra.bound := by
    simp only [model_adv350B3Span14_46,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B3Span14_46.signs i (model_adv350B3Span14_46.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B3Span14_46 p (73/20 : ℝ) (37/10:ℚ) (37/27:ℚ) supportGridAdverse375BLowerB3Span14N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB3Span14N64,support_adv350B3Span14_46,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B3Span14_46 valid_adv350B3Span14_46
private def model_adv350B3Span14_47 : ChartReplay 64 51 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB3Span14N64 (by decide) (37/27:ℚ) 1078556260241409515708336259850609852307339176362024601506999319624207112598205645495704094647411656372089348460003358395431574220334855235836042097648277338844955331382856094371033592125870490212301142099184291667091828588215754673569967550070483046100685501845525249503578624997895992679476627327868318107282035352009104033304012275096862348314188818206568570259421417301615806471311302010950232841781831081877263801647518856699953336046707769088261335358314118100177500191879076536917940682541418202164353559007961417844325815729305689526158024167232361808307321729982455582416133489859402985304821478042966626387989482693121178002267902228540594601933718866815217038345105370687506942402449534539052501702331744402299253716800216198530297553085673918902614714639895106359889740277050106267963906226715417983966560349119076362995874634648928540644141630507736520049297499774838581241269954138834352956035637591677847897559382018520387914027612362768765464440079534598552953702205634532547020822379230520281380540520521620705293335063574301368064735713783515663464401029984491432201951723896337308770453696027951614943442812436048078935084182288111052994136354655122594070829978928732149179995730100640492946490104796533744529813414930166590269314328181101410070063625747328033203301031586691339318096796956227501878285 j.val
  caps := ![cap_adv350B3Span14_45_5,cap_adv350B3Span14_45_7,cap_adv350B3Span14_45_6,cap_adv350B3Span14_45_8,cap_adv350B3Span14_45_10,cap_adv350B3Span14_46_7,cap_adv350B3Span14_45_9,cap_adv350B3Span14_46_9]
  extra := asRow 0 0

private def leaf_adv350B3Span14_47_0 : ReplayLeaf 51 8 := (decodeReplayLeaf 16 4309457660421772565296833577594315619068597419557615427366860724642263531093881440623394117366520002010781786073257586448790048043902049425849458960506869581089274157855819414204787911125622933096847403423974431804894065002042843004622608040226946 (-49634919195130629/10000000000000000:ℚ) true)
private def leaf_adv350B3Span14_47_1 : ReplayLeaf 51 8 := (decodeReplayLeaf 16 4160540295012845643676069176367860731420188882750588629857924270758028957922482636467989172793091624193785514689384507045436007138206435633807433714728365851427700293892669598376426036172465042054212085809648972846463424190576605723971841053331586 (-239598688266592719/50000000000000000:ℚ) true)
private def leaf_adv350B3Span14_47_2 : ReplayLeaf 51 8 := (decodeReplayLeaf 16 4219588636353898898634465681398670301674186723147091295470151420154893879690360198411030918233240477242821815895471249891463485347578536968492179089735854994949770048950038652455822878113350274867940582239073047473149360548257817247501675124220033 (-48599837210231199/10000000000000000:ℚ) true)
private def leaf_adv350B3Span14_47_3 : ReplayLeaf 51 8 := (decodeReplayLeaf 16 4282119009622416607056723507424900029439108531491731096410112662212832809360798666458332348653803556433607861305638848108458802452324991667281594276034868235138661347409299355640762550951477116865402477636592323919417808704821776444714522360049793 (-2466002039689227/500000000000000:ℚ) true)
private def leaf_adv350B3Span14_47_4 : ReplayLeaf 51 8 := (decodeReplayLeaf 16 3299168743172701140939950122853039644234823682397867185970887642875602362189500774968277759356337539494699663764949435553232295770185438964578302484133059197014815816568677180414032745661047810103477663923033766970200701794989495470149231875940481 (-2430124334738876445117/500000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_47_5 : ReplayLeaf 51 8 := (decodeReplayLeaf 16 4273460540787459119464896931703812248669374252408807131962166000323791681324058897832195564011867934678233530043409749622790156108596615794064950444704836731984609430777437197965082768511766974123784985326359550462186815480607986342166162023579776 (-2461015834480657587039/500000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_47_6 : ReplayLeaf 51 8 := (decodeReplayLeaf 16 3917590017038955658074322816757690486294432255602946189895723510882827039093870259967908125098457552645874759888235189226657640787471151691580626063703421126583157371889338432001877662694525594718721581456173739725101364648363611468630683253309571 (-3056075224649011251/625000000000000000:ℚ) true)
private def leaf_adv350B3Span14_47_7 : ReplayLeaf 51 8 := (decodeReplayLeaf 16 3073796393121138065691473853083895283092181567266234030399372528246913963839051024170433860419956270572201927745077882085005149635137060667679132403431069455925333410547696509315455438491493037962346683781463470856909178734893494798663074840883462 (-619196102842798276677/125000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_47_8 : ReplayLeaf 51 8 := (decodeReplayLeaf 16 2353473871518329061954915132285485345252825575088494935747619628271103273413278154790122415542722564806911420554493288416580973583337024823568095003767114614592581210796856651997175462532202023550723823640806576066085672496214154630246951566758150 (-30914516681839682541/6250000000000000000:ℚ) true)
private def leaf_adv350B3Span14_47_9 : ReplayLeaf 51 8 := (decodeReplayLeaf 16 4164986271776762075606333153934449471465042786733243932618906993607394644344731510546157082923937595457810350262292981285058624521693923715025653603492405127662478564276357227459445145547853236557145925414394998589477580692793968623341323217993857 (-48313045628138697/10000000000000000:ℚ) true)
private def leaf_adv350B3Span14_47_10 : ReplayLeaf 51 8 := (decodeReplayLeaf 16 3854537168373918589827513636922096631860465888414929695986405992435470329309393786973632244598566987668498605436915031142246412663236092686116211848650903613238540362924986479599407100255464036791810220998083574019933325274666834776783603030958211 (-2330864490546155421/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_47_11 : ReplayLeaf 51 8 := (decodeReplayLeaf 16 2074207190625289708664059910274568501523536643819825209349219130965493242482598415898546881850147281170553191588703823425570705217755247142044630590547933838061057392034548327888294559728695926183606044123319597409751724057555580154491662655586566 (-613318513437880701291/125000000000000000000:ℚ) true)

private def tree_adv350B3Span14_47 : ChartTree 51 8 :=
  .split 2 true
    (.split 0 false
      (.split 1 false
        (.split 2 false
          (.split 0 true
            (.leaf leaf_adv350B3Span14_47_0)
            (.leaf leaf_adv350B3Span14_47_1))
          (.leaf leaf_adv350B3Span14_47_2))
        (.split 2 false
          (.leaf leaf_adv350B3Span14_47_3)
          (.leaf leaf_adv350B3Span14_47_4)))
      (.split 0 true
        (.split 1 false
          (.leaf leaf_adv350B3Span14_47_5)
          (.leaf leaf_adv350B3Span14_47_6))
        (.split 2 false
          (.leaf leaf_adv350B3Span14_47_7)
          (.leaf leaf_adv350B3Span14_47_8))))
    (.split 0 false
      (.leaf leaf_adv350B3Span14_47_9)
      (.split 0 true
        (.leaf leaf_adv350B3Span14_47_10)
        (.leaf leaf_adv350B3Span14_47_11)))

private theorem support_adv350B3Span14_47 : ∀ j, ((model_adv350B3Span14_47.support j).witness).Valid supportGridAdverse375BLowerB3Span14N64 (37/27:ℚ) := by
  decide +kernel

private theorem leaf_adv350B3Span14_47_0_valid : leaf_adv350B3Span14_47_0.Valid model_adv350B3Span14_47 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_47) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false) leaf_adv350B3Span14_47_0 (by decide +kernel)
private theorem leaf_adv350B3Span14_47_1_valid : leaf_adv350B3Span14_47_1.Valid model_adv350B3Span14_47 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_47) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_adv350B3Span14_47_1 (by decide +kernel)
private theorem leaf_adv350B3Span14_47_2_valid : leaf_adv350B3Span14_47_2.Valid model_adv350B3Span14_47 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_47) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) leaf_adv350B3Span14_47_2 (by decide +kernel)
private theorem leaf_adv350B3Span14_47_3_valid : leaf_adv350B3Span14_47_3.Valid model_adv350B3Span14_47 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_47) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false) leaf_adv350B3Span14_47_3 (by decide +kernel)
private theorem leaf_adv350B3Span14_47_4_valid : leaf_adv350B3Span14_47_4.Valid model_adv350B3Span14_47 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_47) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) leaf_adv350B3Span14_47_4 (by decide +kernel)
private theorem leaf_adv350B3Span14_47_5_valid : leaf_adv350B3Span14_47_5.Valid model_adv350B3Span14_47 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_47) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 1 false false) leaf_adv350B3Span14_47_5 (by decide +kernel)
private theorem leaf_adv350B3Span14_47_6_valid : leaf_adv350B3Span14_47_6.Valid model_adv350B3Span14_47 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_47) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 1 false true) leaf_adv350B3Span14_47_6 (by decide +kernel)
private theorem leaf_adv350B3Span14_47_7_valid : leaf_adv350B3Span14_47_7.Valid model_adv350B3Span14_47 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_47) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 2 false false) leaf_adv350B3Span14_47_7 (by decide +kernel)
private theorem leaf_adv350B3Span14_47_8_valid : leaf_adv350B3Span14_47_8.Valid model_adv350B3Span14_47 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_47) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 2 false true) leaf_adv350B3Span14_47_8 (by decide +kernel)
private theorem leaf_adv350B3Span14_47_9_valid : leaf_adv350B3Span14_47_9.Valid model_adv350B3Span14_47 (((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_47) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false false) leaf_adv350B3Span14_47_9 (by decide +kernel)
private theorem leaf_adv350B3Span14_47_10_valid : leaf_adv350B3Span14_47_10.Valid model_adv350B3Span14_47 ((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_47) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 0 true false) leaf_adv350B3Span14_47_10 (by decide +kernel)
private theorem leaf_adv350B3Span14_47_11_valid : leaf_adv350B3Span14_47_11.Valid model_adv350B3Span14_47 ((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_47) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 0 true true) leaf_adv350B3Span14_47_11 (by decide +kernel)

private theorem valid_adv350B3Span14_47 : tree_adv350B3Span14_47.Valid model_adv350B3Span14_47 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_adv350B3Span14_47_0_valid,leaf_adv350B3Span14_47_1_valid⟩,leaf_adv350B3Span14_47_2_valid⟩,⟨leaf_adv350B3Span14_47_3_valid,leaf_adv350B3Span14_47_4_valid⟩⟩,⟨⟨leaf_adv350B3Span14_47_5_valid,leaf_adv350B3Span14_47_6_valid⟩,⟨leaf_adv350B3Span14_47_7_valid,leaf_adv350B3Span14_47_8_valid⟩⟩⟩,⟨leaf_adv350B3Span14_47_9_valid,⟨leaf_adv350B3Span14_47_10_valid,leaf_adv350B3Span14_47_11_valid⟩⟩⟩

theorem middlePrimal_replay_adv350B3Span14_47 (p : ℝ) (hpa : (73/20 : ℝ)≤p) (hpb : p≤(37/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,true],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B3Span14_47.orders model_adv350B3Span14_47.signs := by
    simpa only [model_adv350B3Span14_47,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B3Span14_47.orders model_adv350B3Span14_47.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B3Span14_47.orders model_adv350B3Span14_47.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B3Span14_47.caps j).Valid (73/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B3Span14_45_5_valid
    · exact cap_adv350B3Span14_45_7_valid
    · exact cap_adv350B3Span14_45_6_valid
    · exact cap_adv350B3Span14_45_8_valid
    · exact cap_adv350B3Span14_45_10_valid
    · exact cap_adv350B3Span14_46_7_valid
    · exact cap_adv350B3Span14_45_9_valid
    · exact cap_adv350B3Span14_46_9_valid
  have hExtra : model_adv350B3Span14_47.extra.eval (chartPoint p X)≤model_adv350B3Span14_47.extra.bound := by
    simp only [model_adv350B3Span14_47,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B3Span14_47.signs i (model_adv350B3Span14_47.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B3Span14_47 p (73/20 : ℝ) (37/10:ℚ) (37/27:ℚ) supportGridAdverse375BLowerB3Span14N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB3Span14N64,support_adv350B3Span14_47,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B3Span14_47 valid_adv350B3Span14_47
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (73/20 : ℝ)≤p) (hb : p≤(37/10 : ℝ))
    (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 3 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![true,false,false]],![![true,true,true],![true,false,false],![false,false,false]],![![true,true,true],![false,false,true],![true,true,true]]]
    OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B3Span14_45 p ha hb X h
  · exact middlePrimal_replay_adv350B3Span14_46 p ha hb X h
  · exact middlePrimal_replay_adv350B3Span14_47 p ha hb X h

#print axioms solution
