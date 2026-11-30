-- Prove2me | solution 1 for Hlawka350.advB3Span14p20
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:18:01.132973+00:00
-- url     : https://prove2.me/submissions/715f71b0-34ed-4a5a-bef1-2533f6b63709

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
private def cap_adv350B3Span14_63_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000021053/10000000000000:ℚ),(2122099/50000000:ℚ),(2122099/50000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_63_0_valid : cap_adv350B3Span14_63_0.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_63_0) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_63_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000021053/10000000000000:ℚ),(2122099/50000000:ℚ),(27753/4000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_63_1_valid : cap_adv350B3Span14_63_1.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_63_1) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(31728609233/5000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31728609233/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_63_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000005423/5000000000000:ℚ),(27753/4000000:ℚ),(27753/4000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_63_2_valid : cap_adv350B3Span14_63_2.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_63_2) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(31728609233/5000000000000:ℚ)⟩,⟨(31728609233/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31728609233/5000000000000:ℚ),(31728609233/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_63_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9822481371053/10000000000000:ℚ),(21583/3125000:ℚ),(7794571/100000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_63_3_valid : cap_adv350B3Span14_63_3.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_63_3) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(31728609233/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(31728609233/5000000000000:ℚ),(31728609233/5000000000000:ℚ)⟩,⟨(31728609233/5000000000000:ℚ),(31864015683/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_63_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9822481385481/10000000000000:ℚ),(1056369/25000000:ℚ),(7794571/100000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_63_4_valid : cap_adv350B3Span14_63_4.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_63_4) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(31728609233/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31728609233/5000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_63_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000021053/10000000000000:ℚ),(27753/4000000:ℚ),(2122099/50000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_63_5_valid : cap_adv350B3Span14_63_5.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_63_5) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(31728609233/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31728609233/5000000000000:ℚ),(31864015683/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_63_6 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9822481385481/10000000000000:ℚ),(7794571/100000000:ℚ),(1056369/25000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_63_6_valid : cap_adv350B3Span14_63_6.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_63_6) (p:=(73/20:ℚ)) (caps:=![⟨(31728609233/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31728609233/5000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_63_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8333092737817/10000000000000:ℚ),(4697793/12500000:ℚ),(25141/625000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_63_7_valid : cap_adv350B3Span14_63_7.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_63_7) (p:=(73/20:ℚ)) (caps:=![⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_63_8 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(83330927391/100000000000:ℚ),(10045983/50000000:ℚ),(4697793/12500000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_63_8_valid : cap_adv350B3Span14_63_8.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_63_8) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_63_9 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000037817/10000000000000:ℚ),(20913271/100000000:ℚ),(20913271/100000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_63_9_valid : cap_adv350B3Span14_63_9.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_63_9) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_63_10 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000037817/10000000000000:ℚ),(20913271/100000000:ℚ),(2122099/50000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_63_10_valid : cap_adv350B3Span14_63_10.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_63_10) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_63_11 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8333092737817/10000000000000:ℚ),(25141/625000:ℚ),(4697793/12500000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_63_11_valid : cap_adv350B3Span14_63_11.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_63_11) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_63_12 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000037817/10000000000000:ℚ),(2122099/50000000:ℚ),(20913271/100000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_63_12_valid : cap_adv350B3Span14_63_12.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_63_12) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_63_13 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(83330927391/100000000000:ℚ),(4697793/12500000:ℚ),(10045983/50000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_63_13_valid : cap_adv350B3Span14_63_13.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_63_13) (p:=(73/20:ℚ)) (caps:=![⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B3Span14_63 : ChartReplay 64 51 14 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB3Span14N64 (by decide) (37/27:ℚ) 1050596796916540307563952566164778960867635636209950812997095065982304943648378457975970537040143687617118778739938255992080405363182355282487758306162297146287086530291877865446781890106150911482321660686014815333839559922961775078905278112687459417278451469631473198014871700333988576407350722156759327406832256344457848224139152327695877230408974808066306296871219236139301313383494561983455524027703035399600146399926875774698153373791212529978700434072989405664091784951755214244921968776778755900146942370120805311571683335336999859438717432411586754173525338579130215342026869632452090401223288618778031190483086696122730534377497538843483946007101202776742350971686652781296654072499831251570898220397109631662638873075916499387270531055262221553581780439170633411015773383802102681823545293593865766842886611187264376425358553113118576399278928957099423015455646873463165021287409911337671400250487181770787083899401760813045187803510298522715601564582932633628208400089921150417831854431075134524745639346182230728623718453047596593322963666891210721741813945030203844284703960508711138346096270695364927979889064229050341824334203707515399839439708307897514549816856947764838053811961052442877195736957475442488060231207694624800978642714668290812549771791375286008704331818586354901645289820591790267867006293 j.val
  caps := ![cap_adv350B3Span14_63_0,cap_adv350B3Span14_63_1,cap_adv350B3Span14_63_2,cap_adv350B3Span14_63_3,cap_adv350B3Span14_63_4,cap_adv350B3Span14_63_5,cap_adv350B3Span14_63_6,cap_adv350B3Span14_63_7,cap_adv350B3Span14_63_8,cap_adv350B3Span14_63_9,cap_adv350B3Span14_63_10,cap_adv350B3Span14_63_11,cap_adv350B3Span14_63_12,cap_adv350B3Span14_63_13]
  extra := asRow 0 0

private def leaf_adv350B3Span14_63_0 : ReplayLeaf 51 14 := (decodeReplayLeaf 16 4325262052786541874465909884648408991053560211486506092741667294430083435724060005863152006603851665568305893043169777608743161953671233499733856769598877309268280616095996978519001282053862126196431216204601624995407338953391854875204365713645698 (-49816948695698211/10000000000000000:ℚ) true)
private def leaf_adv350B3Span14_63_1 : ReplayLeaf 51 14 := (decodeReplayLeaf 16 4273159229885273929753206384334385499526145093142620537701391971245416067865181152424005485388207877171696574890627653248211788639413231997886180562777963651295321615439487578742460065196017373070425194616975361417293598532850579346259563230388354 (-2460842302335012489/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_63_2 : ReplayLeaf 51 14 := (decodeReplayLeaf 16 4168123312098119034662344157983175105218812354290628840510453140250288281362363997493471097277134828357954409548626539938600736783906598611581993283146159936544179188600145752986118529855600708778104467714641284508105812465595810046719231814869122 (-1200176897846457711/250000000000000000:ℚ) true)
private def leaf_adv350B3Span14_63_3 : ReplayLeaf 51 14 := (decodeReplayLeaf 16 4292786556415386883340138793113315355150268841047570531466390985743398114726358245272422246247028693046165666466428549575453778090358646607670481237045719301133011805535915089309470027592107161052954911053100288413126000936338139037383454228426882 (-2472145365594255819/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_63_4 : ReplayLeaf 51 14 := (decodeReplayLeaf 16 4177346556546154505514441587507511270888148305182540167135944600554344138950795822745237180095034631837119013617541207080829549921341837619763911045138859915570595650053979688454550197864147145435417468398400172018383156879189260129767135765459072 (-24056653291466337/5000000000000000:ℚ) true)
private def leaf_adv350B3Span14_63_5 : ReplayLeaf 51 14 := (decodeReplayLeaf 16 4017637035824541696085893710208001004652330340829593074904221453808310998286840928576810738767752387942072212810756268420647440225929380814638995492962215570837267269577843826467774770622281018761545215171922816925883376088512236397849043676274818 (-46273824779531337/10000000000000000:ℚ) true)
private def leaf_adv350B3Span14_63_6 : ReplayLeaf 51 14 := (decodeReplayLeaf 16 4212059796885893562561006401068089359416214758583470864356077544568251754250236702507756174324747033011310273856818222226242221169415279002779013435906308829308510148863602263257375008863097385845272154410005674791274854744532813410242358791479426 (-2425656116795224047/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_63_7 : ReplayLeaf 51 14 := (decodeReplayLeaf 16 4182520675276755189115138490573641960083551658883447819725131415559608429612920388697398101473668567828588125851196949737627435199098457634165412250382337005817228514873771682578886869999393079754968044040147020359461141253101464852535369252835458 (-2408645022563758071/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_63_8 : ReplayLeaf 51 14 := (decodeReplayLeaf 16 4102240672714264695920230349118131380156850458193207522246328684879220812043529477515927816904253985600901711618814705360497334054113831791817646280203022598015703073635755224282649108558354172574812064027132194505776860165125057713998623000354946 (-5906032802329599/1250000000000000:ℚ) true)
private def leaf_adv350B3Span14_63_9 : ReplayLeaf 51 14 := (decodeReplayLeaf 16 4314989455614063032798535494175074599316540930226883768740493272857345898032269423806766508458622209847762569127079700089689058615643239916938695034063031781336497184900793829118039638468525090155798591049304847009088959326669152499071376341594242 (-2484931644665115171/500000000000000000:ℚ) true)

private def tree_adv350B3Span14_63 : ChartTree 51 14 :=
  .split 2 false
    (.split 1 true
      (.split 2 true
        (.split 1 false
          (.split 0 true
            (.split 0 false
              (.split 2 false
                (.split 1 true
                  (.split 2 true
                    (.leaf leaf_adv350B3Span14_63_0)
                    (.leaf leaf_adv350B3Span14_63_1))
                  (.leaf leaf_adv350B3Span14_63_2))
                (.leaf leaf_adv350B3Span14_63_3))
              (.leaf leaf_adv350B3Span14_63_4))
            (.leaf leaf_adv350B3Span14_63_5))
          (.leaf leaf_adv350B3Span14_63_6))
        (.leaf leaf_adv350B3Span14_63_7))
      (.leaf leaf_adv350B3Span14_63_8))
    (.leaf leaf_adv350B3Span14_63_9)

private theorem support_adv350B3Span14_63 : ∀ j, ((model_adv350B3Span14_63.support j).witness).Valid supportGridAdverse375BLowerB3Span14N64 (37/27:ℚ) := by
  decide +kernel

private theorem leaf_adv350B3Span14_63_0_valid : leaf_adv350B3Span14_63_0.Valid model_adv350B3Span14_63 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_63) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false) leaf_adv350B3Span14_63_0 (by decide +kernel)
private theorem leaf_adv350B3Span14_63_1_valid : leaf_adv350B3Span14_63_1.Valid model_adv350B3Span14_63 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_63) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_adv350B3Span14_63_1 (by decide +kernel)
private theorem leaf_adv350B3Span14_63_2_valid : leaf_adv350B3Span14_63_2.Valid model_adv350B3Span14_63 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_63) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_adv350B3Span14_63_2 (by decide +kernel)
private theorem leaf_adv350B3Span14_63_3_valid : leaf_adv350B3Span14_63_3.Valid model_adv350B3Span14_63 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_63) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false true) leaf_adv350B3Span14_63_3 (by decide +kernel)
private theorem leaf_adv350B3Span14_63_4_valid : leaf_adv350B3Span14_63_4.Valid model_adv350B3Span14_63 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_63) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false true) leaf_adv350B3Span14_63_4 (by decide +kernel)
private theorem leaf_adv350B3Span14_63_5_valid : leaf_adv350B3Span14_63_5.Valid model_adv350B3Span14_63 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_63) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true true) leaf_adv350B3Span14_63_5 (by decide +kernel)
private theorem leaf_adv350B3Span14_63_6_valid : leaf_adv350B3Span14_63_6.Valid model_adv350B3Span14_63 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_63) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_adv350B3Span14_63_6 (by decide +kernel)
private theorem leaf_adv350B3Span14_63_7_valid : leaf_adv350B3Span14_63_7.Valid model_adv350B3Span14_63 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_63) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_adv350B3Span14_63_7 (by decide +kernel)
private theorem leaf_adv350B3Span14_63_8_valid : leaf_adv350B3Span14_63_8.Valid model_adv350B3Span14_63 (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_63) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true) leaf_adv350B3Span14_63_8 (by decide +kernel)
private theorem leaf_adv350B3Span14_63_9_valid : leaf_adv350B3Span14_63_9.Valid model_adv350B3Span14_63 ((tailRatioRanges (1:ℚ)).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_63) (R:=(tailRatioRanges (1:ℚ)).bisect 2 false true) leaf_adv350B3Span14_63_9 (by decide +kernel)

private theorem valid_adv350B3Span14_63 : tree_adv350B3Span14_63.Valid model_adv350B3Span14_63 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv350B3Span14_63_0_valid,leaf_adv350B3Span14_63_1_valid⟩,leaf_adv350B3Span14_63_2_valid⟩,leaf_adv350B3Span14_63_3_valid⟩,leaf_adv350B3Span14_63_4_valid⟩,leaf_adv350B3Span14_63_5_valid⟩,leaf_adv350B3Span14_63_6_valid⟩,leaf_adv350B3Span14_63_7_valid⟩,leaf_adv350B3Span14_63_8_valid⟩,leaf_adv350B3Span14_63_9_valid⟩

theorem middlePrimal_replay_adv350B3Span14_63 (p : ℝ) (hpa : (73/20 : ℝ)≤p) (hpb : p≤(37/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B3Span14_63.orders model_adv350B3Span14_63.signs := by
    simpa only [model_adv350B3Span14_63,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B3Span14_63.orders model_adv350B3Span14_63.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B3Span14_63.orders model_adv350B3Span14_63.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B3Span14_63.caps j).Valid (73/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B3Span14_63_0_valid
    · exact cap_adv350B3Span14_63_1_valid
    · exact cap_adv350B3Span14_63_2_valid
    · exact cap_adv350B3Span14_63_3_valid
    · exact cap_adv350B3Span14_63_4_valid
    · exact cap_adv350B3Span14_63_5_valid
    · exact cap_adv350B3Span14_63_6_valid
    · exact cap_adv350B3Span14_63_7_valid
    · exact cap_adv350B3Span14_63_8_valid
    · exact cap_adv350B3Span14_63_9_valid
    · exact cap_adv350B3Span14_63_10_valid
    · exact cap_adv350B3Span14_63_11_valid
    · exact cap_adv350B3Span14_63_12_valid
    · exact cap_adv350B3Span14_63_13_valid
  have hExtra : model_adv350B3Span14_63.extra.eval (chartPoint p X)≤model_adv350B3Span14_63.extra.bound := by
    simp only [model_adv350B3Span14_63,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B3Span14_63.signs i (model_adv350B3Span14_63.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B3Span14_63 p (73/20 : ℝ) (37/10:ℚ) (37/27:ℚ) supportGridAdverse375BLowerB3Span14N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB3Span14N64,support_adv350B3Span14_63,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B3Span14_63 valid_adv350B3Span14_63
private def model_adv350B3Span14_64 : ChartReplay 64 28 5 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB3Span14N64 (by decide) (37/27:ℚ) 41207221718875924318150271998041117875215343032321152819214533713951770335238002704266104516086494972482728730704394068860891359069550102358433548449875354795475086949681725812927856962003704560343199480808938615326440343304622612891016534166144404049413795521932270572493150115585071947824698429668205587239581169364965254099729988890449474366630400096640303358197686402484398358885537865460494995032322828771413968690195882714448391679571896913140575176659847430247991243581201504093263149736179614306682203478522074522930729415516965799766953050363787224714735832926035756810612170766244121539801691505960068370085180750298169159633097733744257576030808676759254802531310371911506966224853713633757347856076695320868249318 j.val
  caps := ![cap_adv350B3Span14_63_0,cap_adv350B3Span14_63_7,cap_adv350B3Span14_63_10,cap_adv350B3Span14_63_8,cap_adv350B3Span14_63_9]
  extra := asRow 0 0

private def leaf_adv350B3Span14_64_0 : ReplayLeaf 28 5 := (decodeReplayLeaf 16 4314502508231942576679235477935166301749982193494520530122559649138084199985617798139940379248262504365575843126561482382318299234856940263716346597845858233048299716955802930290983898604443726529924642685611099400345370100131765943940669781610624 (-2484651163459127661/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_64_1 : ReplayLeaf 28 5 := (decodeReplayLeaf 16 4130896568927291633216028186383822851485931714780288274536207773232910165491441725238887517044642534109389889922493384232507888994435994949443224197961184568745737242727873163228583283320439883958041854628114066581176865580027038883039157279035520 (-148682222511933928953/31250000000000000000:ℚ) true)
private def leaf_adv350B3Span14_64_2 : ReplayLeaf 28 5 := (decodeReplayLeaf 16 4166407783056740805417954614594620239450604504329593266750200534065874855873775213724525704967078478741247945730781896499434838432353183800359718196686309732560985561865239156512859273438297819654608061851420227304137202585713698702829441787150466 (-599841466854906417/125000000000000000:ℚ) true)
private def leaf_adv350B3Span14_64_3 : ReplayLeaf 28 5 := (decodeReplayLeaf 16 4193695460011389101538750730016995102506012614113585175607454788296052069786626244174948054247326589964750106517183049341710636879574731406826920301422475639387027408151953635277012145217208957099300939997333787057550031560251947177105095262204034 (-1207540185774726687/250000000000000000:ℚ) true)
private def leaf_adv350B3Span14_64_4 : ReplayLeaf 28 5 := (decodeReplayLeaf 16 4054249436071877482103205864049236859622442251172525658704373505689478195417671655267594057006612448853339344049712737015907017973869491503656860420599398918274120126760175701209258189164321705687108912884798315395449850389324161046038321214218370 (-2334775727869881171/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_64_5 : ReplayLeaf 28 5 := (decodeReplayLeaf 16 4009514612837352633285816257354565658871684454705427286623804616641315433629534989746987314270293670513703703411685987435683548997038673203298747885064085351315109302550299719487794123650544875749472459301066030930095789329849827685666735639158914 (-2309013667102413/500000000000000:ℚ) true)
private def leaf_adv350B3Span14_64_6 : ReplayLeaf 28 5 := (decodeReplayLeaf 16 3989358247084012202366709200533253512953762024518904478267459983722186256219476171080688941410692981440272093374168419218470768727411223688992834884693948275611491605738376461478616583731596254873407526485466959868884409649628707533531708636528770 (-4594811937084663/1000000000000000:ℚ) true)

private def tree_adv350B3Span14_64 : ChartTree 28 5 :=
  .split 0 true
    (.split 2 true
      (.split 1 true
        (.split 2 false
          (.split 1 false
            (.split 0 false
              (.leaf leaf_adv350B3Span14_64_0)
              (.leaf leaf_adv350B3Span14_64_1))
            (.leaf leaf_adv350B3Span14_64_2))
          (.leaf leaf_adv350B3Span14_64_3))
        (.leaf leaf_adv350B3Span14_64_4))
      (.leaf leaf_adv350B3Span14_64_5))
    (.leaf leaf_adv350B3Span14_64_6)

private theorem support_adv350B3Span14_64 : ∀ j, ((model_adv350B3Span14_64.support j).witness).Valid supportGridAdverse375BLowerB3Span14N64 (37/27:ℚ) := by
  decide +kernel

private theorem leaf_adv350B3Span14_64_0_valid : leaf_adv350B3Span14_64_0.Valid model_adv350B3Span14_64 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_64) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false) leaf_adv350B3Span14_64_0 (by decide +kernel)
private theorem leaf_adv350B3Span14_64_1_valid : leaf_adv350B3Span14_64_1.Valid model_adv350B3Span14_64 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_64) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) leaf_adv350B3Span14_64_1 (by decide +kernel)
private theorem leaf_adv350B3Span14_64_2_valid : leaf_adv350B3Span14_64_2.Valid model_adv350B3Span14_64 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_64) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv350B3Span14_64_2 (by decide +kernel)
private theorem leaf_adv350B3Span14_64_3_valid : leaf_adv350B3Span14_64_3.Valid model_adv350B3Span14_64 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_64) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_adv350B3Span14_64_3 (by decide +kernel)
private theorem leaf_adv350B3Span14_64_4_valid : leaf_adv350B3Span14_64_4.Valid model_adv350B3Span14_64 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_64) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true true) leaf_adv350B3Span14_64_4 (by decide +kernel)
private theorem leaf_adv350B3Span14_64_5_valid : leaf_adv350B3Span14_64_5.Valid model_adv350B3Span14_64 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_64) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true true) leaf_adv350B3Span14_64_5 (by decide +kernel)
private theorem leaf_adv350B3Span14_64_6_valid : leaf_adv350B3Span14_64_6.Valid model_adv350B3Span14_64 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_64) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_adv350B3Span14_64_6 (by decide +kernel)

private theorem valid_adv350B3Span14_64 : tree_adv350B3Span14_64.Valid model_adv350B3Span14_64 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_adv350B3Span14_64_0_valid,leaf_adv350B3Span14_64_1_valid⟩,leaf_adv350B3Span14_64_2_valid⟩,leaf_adv350B3Span14_64_3_valid⟩,leaf_adv350B3Span14_64_4_valid⟩,leaf_adv350B3Span14_64_5_valid⟩,leaf_adv350B3Span14_64_6_valid⟩

theorem middlePrimal_replay_adv350B3Span14_64 (p : ℝ) (hpa : (73/20 : ℝ)≤p) (hpb : p≤(37/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B3Span14_64.orders model_adv350B3Span14_64.signs := by
    simpa only [model_adv350B3Span14_64,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B3Span14_64.orders model_adv350B3Span14_64.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B3Span14_64.orders model_adv350B3Span14_64.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B3Span14_64.caps j).Valid (73/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B3Span14_63_0_valid
    · exact cap_adv350B3Span14_63_7_valid
    · exact cap_adv350B3Span14_63_10_valid
    · exact cap_adv350B3Span14_63_8_valid
    · exact cap_adv350B3Span14_63_9_valid
  have hExtra : model_adv350B3Span14_64.extra.eval (chartPoint p X)≤model_adv350B3Span14_64.extra.bound := by
    simp only [model_adv350B3Span14_64,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B3Span14_64.signs i (model_adv350B3Span14_64.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B3Span14_64 p (73/20 : ℝ) (37/10:ℚ) (37/27:ℚ) supportGridAdverse375BLowerB3Span14N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB3Span14N64,support_adv350B3Span14_64,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B3Span14_64 valid_adv350B3Span14_64
private def cap_adv350B3Span14_65_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6797200600637/10000000000000:ℚ),(36161373/100000000:ℚ),(36161373/100000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_65_7_valid : cap_adv350B3Span14_65_7.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_65_7) (p:=(73/20:ℚ)) (caps:=![⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B3Span14_65 : ChartReplay 64 82 9 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB3Span14N64 (by decide) (37/27:ℚ) 44212049385300617551698075949054018588963072252753807261082668657156949796222960529225598510360562505166994924319807357058111592723106553789761204547926609525209705582080290649361888464891334535317451306347418749627125161878511003847389947901475004023072320774951182028771629331891778711147515415204414172739541262589362536628725376573193093552713634647735029397112134000682588511798478522578283680205340986676080434699658730192875105802104089937236529417519697639689394602425884855541484066418499587258940901247468126891870012086266225655086387516648669961926757161729313876068134060594705690901015124008329185425576676633299840617777405950889189226017504609428376527970775049955120764485532024578574117687305484606386513533165923951708799680533968284511305701612557966815784489774572341215537279003697395078998449144288953314405343988383542983320428778190320094403057651135650953367393484326282795339357989205936756586081482334475333788461613202566296292041031549304339222489833448376749762908672539855681640639387080644386469954858543149264534532907876951924455182682959347389466875840406532287973371875877089991746597457564549625172376786857228333919726032773819234405369873489522634995206122848559947364051155456882429369044515312435629308558166119296614841057953360969253457025195431769158930074223381283556910973106202365389692826479946266653201026502448950417846711262941143342604241354158016279027897830964936662971801847729644225410839300575679602360062857712045592788866778854670898535417330744617922853970825361933764386510842707155703835315719350969055131376342450920678081758926337017164301372277901905875629136594662369589615466982920600473744036553120556255656535784794272127472189781545036771371791001235728890077556963255757940369743843893237274115697378651421978365085882874574002711543660198596749209934818232148578580817911881738435206542816145782890510648056223104203167696885467144632647890239838926090746559762731908943780634700104965385919352075037310092296255282219388744252225565907137379477972601030690329994179274357148301681548100653982897582397103272686059938563162464730898903033592183764805 j.val
  caps := ![cap_adv350B3Span14_63_0,cap_adv350B3Span14_63_11,cap_adv350B3Span14_63_7,cap_adv350B3Span14_63_12,cap_adv350B3Span14_63_10,cap_adv350B3Span14_63_8,cap_adv350B3Span14_63_9,cap_adv350B3Span14_65_7,cap_adv350B3Span14_63_13]
  extra := asRow 0 0

private def leaf_adv350B3Span14_65_0 : ReplayLeaf 82 9 := (decodeReplayLeaf 16 4324070509863703950139415945604705817298510887678632425860273280748354126617457020212717190633060828184951082189484189476559656677226691485171494079328846155911945444318244596500147522612157733662293584250273871973423241923604341729254643373474048 (-6225403106918367/1250000000000000:ℚ) true)
private def leaf_adv350B3Span14_65_1 : ReplayLeaf 82 9 := (decodeReplayLeaf 16 3986608498585321735496099152998151400367884659700830932747340974161610327638947647967450677258747984066586121929642979916419536429876984967868205973833173710603677957742236083427590283442931317481487951378229437281838988628721210703523896822890752 (-2295822471966945051/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_65_2 : ReplayLeaf 82 9 := (decodeReplayLeaf 16 4170208056391785819407993523537449696422431309459945796177498864364863704897547157177457819018381389680979831454453461203372110765387982098628758325801746243300241105672068174393927953123353312352551260060452521418107395287433214877715346944983296 (-48031087398078693/10000000000000000:ℚ) true)
private def leaf_adv350B3Span14_65_3 : ReplayLeaf 82 9 := (decodeReplayLeaf 16 4194202124920562468272753096877461537787195449118266129340666148080588760806302542062273007392558673215155227483829611670059752257838923781715585884712042526648051721791513029846291880829107007456709647262767843399850282002397548447838880786522242 (-48307443832206747/10000000000000000:ℚ) true)
private def leaf_adv350B3Span14_65_4 : ReplayLeaf 82 9 := (decodeReplayLeaf 16 4205180020900907094541865527218184929492757783799678820641111733912962020717909819308795481734266964532881790556508563928839879822973328340502862945197852870052192397125627306200072918963420044362640868721622614488049980927770040753061409677934851 (-2421694147272007929/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_65_5 : ReplayLeaf 82 9 := (decodeReplayLeaf 16 4196324116326101249865723496290718050635208817644245571471797987225831866929218242503673457111653853223016917955058733656257415474362243908593494419300131729014183672800021630165267384376820347019314190447614062338834770324562785072639867449450624 (-151037137996914278307/31250000000000000000:ℚ) true)
private def leaf_adv350B3Span14_65_6 : ReplayLeaf 82 9 := (decodeReplayLeaf 16 4118876040330799686835401912323421011787601907750290034145343968900654687856664341034736511198152199429117309910830829681177590998553756108740827912494592429243869577370624205791752583874125313066051720438113725870809795130305394578568892304646407 (-311090970187360255347/62500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_65_7 : ReplayLeaf 82 9 := (decodeReplayLeaf 16 4266600638611114677002982730397089799364547633354819519813682078897123633982489494242042288936056187547725675735617572384608529929214531730840006343575638655683362917785822621340282118904035688699656029984720425317153281861948516845966040276435200 (-3071331630553209/625000000000000:ℚ) true)
private def leaf_adv350B3Span14_65_8 : ReplayLeaf 82 9 := (decodeReplayLeaf 16 3071014606896851837799007413778235521312944603950260103209336925159008819004162965614637599496591112080445858974219597561255645839052149984241817876317671164354016128276222354148476082585256707341883128060522958973106310063123681560186797122650243 (-2438666920231856228553/500000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_65_9 : ReplayLeaf 82 9 := (decodeReplayLeaf 16 3758367730215708806861465263609705461667931322000661213760709826332962995643029012001553084567769965031785779264393528017175886657954020720289605744259845358275059742607467277479530519431814466360984480881981465281073491799718934996895595017830660 (-2465971308178127721/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_65_10 : ReplayLeaf 82 9 := (decodeReplayLeaf 16 4041789521789962133290971821795993012321927110564360295011301289170801245268322726829924589657529530738240042378077294167663521212986010490971643502669258715467768366359995714994791663447467435062056863487780684738177617488839871255171356384710787 (-622510872616772829/125000000000000000:ℚ) true)
private def leaf_adv350B3Span14_65_11 : ReplayLeaf 82 9 := (decodeReplayLeaf 16 4070882433417656344073113177016132339088294846050469754969899255244394834113560318908187136900279975081644342658718783187091047195229238395206507355848156262198235038811400570746937991066075785526972929674963449877835660991496569582978236584939649 (-2458445020475187339/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_65_12 : ReplayLeaf 82 9 := (decodeReplayLeaf 16 2152555604850616379109992516170278706526042856408800946679644086938068033031444315493294999377188663294083327565064342396656578527998845769048157555706391374143352177540210287922028224160923976935410315191981451214154860326235904994072068327244039 (-311013116034706481391/62500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_65_13 : ReplayLeaf 82 9 := (decodeReplayLeaf 16 1551016206759462763387465728907013715265363473245453302586717224314790943441779572974991295325173333498645185185982258144076808614551667668115842798689995670147304035903283638247059011201579376630956779312105986377126158523013149830349727575081223 (-1230928841249398015929/250000000000000000000:ℚ) true)

private def tree_adv350B3Span14_65 : ChartTree 82 9 :=
  .split 2 false
    (.split 0 false
      (.split 1 true
        (.split 0 true
          (.split 1 false
            (.split 2 true
              (.leaf leaf_adv350B3Span14_65_0)
              (.leaf leaf_adv350B3Span14_65_1))
            (.leaf leaf_adv350B3Span14_65_2))
          (.leaf leaf_adv350B3Span14_65_3))
        (.leaf leaf_adv350B3Span14_65_4))
      (.split 0 true
        (.leaf leaf_adv350B3Span14_65_5)
        (.leaf leaf_adv350B3Span14_65_6)))
    (.split 0 true
      (.split 2 true
        (.split 1 true
          (.split 0 false
            (.leaf leaf_adv350B3Span14_65_7)
            (.leaf leaf_adv350B3Span14_65_8))
          (.leaf leaf_adv350B3Span14_65_9))
        (.leaf leaf_adv350B3Span14_65_10))
      (.split 0 false
        (.leaf leaf_adv350B3Span14_65_11)
        (.split 2 true
          (.leaf leaf_adv350B3Span14_65_12)
          (.leaf leaf_adv350B3Span14_65_13))))

private theorem support_adv350B3Span14_65 : ∀ j, ((model_adv350B3Span14_65.support j).witness).Valid supportGridAdverse375BLowerB3Span14N64 (37/27:ℚ) := by
  decide +kernel

private theorem leaf_adv350B3Span14_65_0_valid : leaf_adv350B3Span14_65_0.Valid model_adv350B3Span14_65 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_65) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true false) leaf_adv350B3Span14_65_0 (by decide +kernel)
private theorem leaf_adv350B3Span14_65_1_valid : leaf_adv350B3Span14_65_1.Valid model_adv350B3Span14_65 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_65) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true true) leaf_adv350B3Span14_65_1 (by decide +kernel)
private theorem leaf_adv350B3Span14_65_2_valid : leaf_adv350B3Span14_65_2.Valid model_adv350B3Span14_65 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_65) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true) leaf_adv350B3Span14_65_2 (by decide +kernel)
private theorem leaf_adv350B3Span14_65_3_valid : leaf_adv350B3Span14_65_3.Valid model_adv350B3Span14_65 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_65) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true true) leaf_adv350B3Span14_65_3 (by decide +kernel)
private theorem leaf_adv350B3Span14_65_4_valid : leaf_adv350B3Span14_65_4.Valid model_adv350B3Span14_65 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_65) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true true) leaf_adv350B3Span14_65_4 (by decide +kernel)
private theorem leaf_adv350B3Span14_65_5_valid : leaf_adv350B3Span14_65_5.Valid model_adv350B3Span14_65 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_65) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true false) leaf_adv350B3Span14_65_5 (by decide +kernel)
private theorem leaf_adv350B3Span14_65_6_valid : leaf_adv350B3Span14_65_6.Valid model_adv350B3Span14_65 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_65) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true true) leaf_adv350B3Span14_65_6 (by decide +kernel)
private theorem leaf_adv350B3Span14_65_7_valid : leaf_adv350B3Span14_65_7.Valid model_adv350B3Span14_65 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_65) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false) leaf_adv350B3Span14_65_7 (by decide +kernel)
private theorem leaf_adv350B3Span14_65_8_valid : leaf_adv350B3Span14_65_8.Valid model_adv350B3Span14_65 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_65) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true) leaf_adv350B3Span14_65_8 (by decide +kernel)
private theorem leaf_adv350B3Span14_65_9_valid : leaf_adv350B3Span14_65_9.Valid model_adv350B3Span14_65 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_65) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true false).bisect 2 true false).bisect 1 true true) leaf_adv350B3Span14_65_9 (by decide +kernel)
private theorem leaf_adv350B3Span14_65_10_valid : leaf_adv350B3Span14_65_10.Valid model_adv350B3Span14_65 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_65) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true false).bisect 2 true true) leaf_adv350B3Span14_65_10 (by decide +kernel)
private theorem leaf_adv350B3Span14_65_11_valid : leaf_adv350B3Span14_65_11.Valid model_adv350B3Span14_65 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_65) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true true).bisect 0 false false) leaf_adv350B3Span14_65_11 (by decide +kernel)
private theorem leaf_adv350B3Span14_65_12_valid : leaf_adv350B3Span14_65_12.Valid model_adv350B3Span14_65 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true true).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_65) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true true).bisect 0 false true).bisect 2 true false) leaf_adv350B3Span14_65_12 (by decide +kernel)
private theorem leaf_adv350B3Span14_65_13_valid : leaf_adv350B3Span14_65_13.Valid model_adv350B3Span14_65 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true true).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_65) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true true).bisect 0 false true).bisect 2 true true) leaf_adv350B3Span14_65_13 (by decide +kernel)

private theorem valid_adv350B3Span14_65 : tree_adv350B3Span14_65.Valid model_adv350B3Span14_65 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_adv350B3Span14_65_0_valid,leaf_adv350B3Span14_65_1_valid⟩,leaf_adv350B3Span14_65_2_valid⟩,leaf_adv350B3Span14_65_3_valid⟩,leaf_adv350B3Span14_65_4_valid⟩,⟨leaf_adv350B3Span14_65_5_valid,leaf_adv350B3Span14_65_6_valid⟩⟩,⟨⟨⟨⟨leaf_adv350B3Span14_65_7_valid,leaf_adv350B3Span14_65_8_valid⟩,leaf_adv350B3Span14_65_9_valid⟩,leaf_adv350B3Span14_65_10_valid⟩,⟨leaf_adv350B3Span14_65_11_valid,⟨leaf_adv350B3Span14_65_12_valid,leaf_adv350B3Span14_65_13_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350B3Span14_65 (p : ℝ) (hpa : (73/20 : ℝ)≤p) (hpb : p≤(37/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![true,false,true],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B3Span14_65.orders model_adv350B3Span14_65.signs := by
    simpa only [model_adv350B3Span14_65,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B3Span14_65.orders model_adv350B3Span14_65.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B3Span14_65.orders model_adv350B3Span14_65.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B3Span14_65.caps j).Valid (73/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B3Span14_63_0_valid
    · exact cap_adv350B3Span14_63_11_valid
    · exact cap_adv350B3Span14_63_7_valid
    · exact cap_adv350B3Span14_63_12_valid
    · exact cap_adv350B3Span14_63_10_valid
    · exact cap_adv350B3Span14_63_8_valid
    · exact cap_adv350B3Span14_63_9_valid
    · exact cap_adv350B3Span14_65_7_valid
    · exact cap_adv350B3Span14_63_13_valid
  have hExtra : model_adv350B3Span14_65.extra.eval (chartPoint p X)≤model_adv350B3Span14_65.extra.bound := by
    simp only [model_adv350B3Span14_65,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B3Span14_65.signs i (model_adv350B3Span14_65.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B3Span14_65 p (73/20 : ℝ) (37/10:ℚ) (37/27:ℚ) supportGridAdverse375BLowerB3Span14N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB3Span14N64,support_adv350B3Span14_65,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B3Span14_65 valid_adv350B3Span14_65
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
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]]]
    let S : Fin 3 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,true,false],![true,true,false]],![![true,true,true],![false,true,false],![true,false,false]],![![true,true,true],![true,false,true],![true,true,true]]]
    OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B3Span14_63 p ha hb X h
  · exact middlePrimal_replay_adv350B3Span14_64 p ha hb X h
  · exact middlePrimal_replay_adv350B3Span14_65 p ha hb X h

#print axioms solution
