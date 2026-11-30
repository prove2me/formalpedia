-- Prove2me | solution 1 for Hlawka350.advB3Span14p24
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:22:54.078917+00:00
-- url     : https://prove2.me/submissions/f029d260-a107-4c11-9186-e6e40cb2023e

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
private def cap_adv350B3Span14_73_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000021053/10000000000000:ℚ),(2122099/50000000:ℚ),(2122099/50000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_73_0_valid : cap_adv350B3Span14_73_0.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_73_0) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_73_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000037817/10000000000000:ℚ),(2122099/50000000:ℚ),(20913271/100000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_73_1_valid : cap_adv350B3Span14_73_1.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_73_1) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_73_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8333092737817/10000000000000:ℚ),(25141/625000:ℚ),(4697793/12500000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_73_2_valid : cap_adv350B3Span14_73_2.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_73_2) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_73_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(83330927391/100000000000:ℚ),(4697793/12500000:ℚ),(10045983/50000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_73_3_valid : cap_adv350B3Span14_73_3.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_73_3) (p:=(73/20:ℚ)) (caps:=![⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_73_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8333092737817/10000000000000:ℚ),(4697793/12500000:ℚ),(25141/625000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_73_4_valid : cap_adv350B3Span14_73_4.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_73_4) (p:=(73/20:ℚ)) (caps:=![⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_73_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(83330927391/100000000000:ℚ),(10045983/50000000:ℚ),(4697793/12500000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_73_5_valid : cap_adv350B3Span14_73_5.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_73_5) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B3Span14_73 : ChartReplay 64 29 6 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB3Span14N64 (by decide) (37/27:ℚ) 2932666440336023116059557586191499373693682542972265932738222833502590123974483504089864458235369437415518351350025713519128481809917818206937542816310111318702605946009583342112796484119736792723316085654738233156066653650421019986787902929885038431234043551819176818568784071940995841686244692170303822602043353002522805696267392406773075046986346107803022324846924088409826683681375283397736029298179096178909807765075497933197162049162771512582654365584729919440592286459831879821552647888366690909002011378728166989811257743867635148097121279528808422735282630306600415713567598419393849628016966287893327214818671763299525302094628539574216832533540703874566453711735662702003698305803609269626023614551458132444921897582571377820205084760948060 j.val
  caps := ![cap_adv350B3Span14_73_0,cap_adv350B3Span14_73_1,cap_adv350B3Span14_73_2,cap_adv350B3Span14_73_3,cap_adv350B3Span14_73_4,cap_adv350B3Span14_73_5]
  extra := asRow 0 0

private def leaf_adv350B3Span14_73_0 : ReplayLeaf 29 6 := (decodeReplayLeaf 16 4322130013476010046051786059092353176965328631690323553164092912095416770374352292235230819819001669118288695274757626002097712675928581503972354745362524848386810825023903231794866952722821237290894212378732225987848804946612037423552847786233984 (-2489043743358774711/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_73_1 : ReplayLeaf 29 6 := (decodeReplayLeaf 16 3931871236950576351605597149016267523981170630901186500216650607580393922204139061703566466648801458391897004007837946189515332783514308605609234126403847727533458655898183610882781630440614921770300315557115388366079714273242737570010265912725634 (-2264300133656518029/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_73_2 : ReplayLeaf 29 6 := (decodeReplayLeaf 16 4091787961011303437623401197108562816226194094201099704000791294243530482087251294201751081598842037961834060684825125970191852310155739387970087272752751989318131528052414344096727820490660348177846869585545313961376929306667880581506901217218817 (-2356393533532902600753/500000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_73_3 : ReplayLeaf 29 6 := (decodeReplayLeaf 16 4041064297079592908299403972189732190705283892192665373093672159883544885060523626305576780910423225289376532819533907779854369187175808097328269637008650857682009110659427290379067663994427252096827719436765922721710884347561238263305666840932480 (-1163591315007675963/250000000000000000:ℚ) true)
private def leaf_adv350B3Span14_73_4 : ReplayLeaf 29 6 := (decodeReplayLeaf 16 4285121413355477245074680007122390651421000254384321794158128093688662659212126917196311233858955543636709217797171798682304460714814828677410590705298255659582077622837334990561329699427611008425806192789544908159205140358840836492218310357553290 (-2467731116462714997/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_73_5 : ReplayLeaf 29 6 := (decodeReplayLeaf 16 4230597710511103438557789645456757827219303768388234743428855816627218207362584300042975721551615861584456662948636256862717453962300433892901782073912713107715230417696531400281175845152107450792610396931095454800036850362092073782238075026858116 (-76135368138621339/15625000000000000:ℚ) true)

private def tree_adv350B3Span14_73 : ChartTree 29 6 :=
  .split 2 true
    (.split 2 false
      (.split 0 false
        (.split 1 false
          (.split 0 true
            (.leaf leaf_adv350B3Span14_73_0)
            (.leaf leaf_adv350B3Span14_73_1))
          (.leaf leaf_adv350B3Span14_73_2))
        (.leaf leaf_adv350B3Span14_73_3))
      (.leaf leaf_adv350B3Span14_73_4))
    (.leaf leaf_adv350B3Span14_73_5)

private theorem support_adv350B3Span14_73 : ∀ j, ((model_adv350B3Span14_73.support j).witness).Valid supportGridAdverse375BLowerB3Span14N64 (37/27:ℚ) := by
  decide +kernel

private theorem leaf_adv350B3Span14_73_0_valid : leaf_adv350B3Span14_73_0.Valid model_adv350B3Span14_73 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_73) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true false) leaf_adv350B3Span14_73_0 (by decide +kernel)
private theorem leaf_adv350B3Span14_73_1_valid : leaf_adv350B3Span14_73_1.Valid model_adv350B3Span14_73 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_73) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true true) leaf_adv350B3Span14_73_1 (by decide +kernel)
private theorem leaf_adv350B3Span14_73_2_valid : leaf_adv350B3Span14_73_2.Valid model_adv350B3Span14_73 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_73) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 1 false true) leaf_adv350B3Span14_73_2 (by decide +kernel)
private theorem leaf_adv350B3Span14_73_3_valid : leaf_adv350B3Span14_73_3.Valid model_adv350B3Span14_73 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_73) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false true) leaf_adv350B3Span14_73_3 (by decide +kernel)
private theorem leaf_adv350B3Span14_73_4_valid : leaf_adv350B3Span14_73_4.Valid model_adv350B3Span14_73 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_73) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) leaf_adv350B3Span14_73_4 (by decide +kernel)
private theorem leaf_adv350B3Span14_73_5_valid : leaf_adv350B3Span14_73_5.Valid model_adv350B3Span14_73 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_73) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv350B3Span14_73_5 (by decide +kernel)

private theorem valid_adv350B3Span14_73 : tree_adv350B3Span14_73.Valid model_adv350B3Span14_73 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_adv350B3Span14_73_0_valid,leaf_adv350B3Span14_73_1_valid⟩,leaf_adv350B3Span14_73_2_valid⟩,leaf_adv350B3Span14_73_3_valid⟩,leaf_adv350B3Span14_73_4_valid⟩,leaf_adv350B3Span14_73_5_valid⟩

theorem middlePrimal_replay_adv350B3Span14_73 (p : ℝ) (hpa : (73/20 : ℝ)≤p) (hpb : p≤(37/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![true,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B3Span14_73.orders model_adv350B3Span14_73.signs := by
    simpa only [model_adv350B3Span14_73,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B3Span14_73.orders model_adv350B3Span14_73.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B3Span14_73.orders model_adv350B3Span14_73.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B3Span14_73.caps j).Valid (73/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B3Span14_73_0_valid
    · exact cap_adv350B3Span14_73_1_valid
    · exact cap_adv350B3Span14_73_2_valid
    · exact cap_adv350B3Span14_73_3_valid
    · exact cap_adv350B3Span14_73_4_valid
    · exact cap_adv350B3Span14_73_5_valid
  have hExtra : model_adv350B3Span14_73.extra.eval (chartPoint p X)≤model_adv350B3Span14_73.extra.bound := by
    simp only [model_adv350B3Span14_73,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B3Span14_73.signs i (model_adv350B3Span14_73.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B3Span14_73 p (73/20 : ℝ) (37/10:ℚ) (37/27:ℚ) supportGridAdverse375BLowerB3Span14N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB3Span14N64,support_adv350B3Span14_73,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B3Span14_73 valid_adv350B3Span14_73
private def cap_adv350B3Span14_74_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000037817/10000000000000:ℚ),(20913271/100000000:ℚ),(20913271/100000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_74_1_valid : cap_adv350B3Span14_74_1.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_74_1) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B3Span14_74 : ChartReplay 64 11 3 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB3Span14N64 (by decide) (37/27:ℚ) 127514020741475498243961071307543031276544231426534281987910261191329291322660175139004349176108226064935724400165314646128947682626690391154096180555393991048488398628529656626160812426488041731060188414588037960666834645003965732590883525284654111278199251528375493422126268837923205 j.val
  caps := ![cap_adv350B3Span14_73_1,cap_adv350B3Span14_74_1,cap_adv350B3Span14_73_3]
  extra := asRow 0 0

private def leaf_adv350B3Span14_74_0 : ReplayLeaf 11 3 := (decodeReplayLeaf 16 4931217864374497844709300267562236213979931295912037580242010405695177903486303800469611320353356508761119278059582870540994991350128155580990946566847298065845539158679785141255780767741848444952198039224014331733262748600365257896891489073005312 (-621663400359472831/125000000000000000:ℚ) true)
private def leaf_adv350B3Span14_74_1 : ReplayLeaf 11 3 := (decodeReplayLeaf 16 3989682687661262565811855164277764029729943011672817408485387080606265661639711240918622406698632948556013256421251493732365769804675810658254630912390481340783447133561934629817841192995216542244915728141799740226944160255525375490807687408824448 (-2297592791947399497/500000000000000000:ℚ) true)

private def tree_adv350B3Span14_74 : ChartTree 11 3 :=
  .split 2 false
    (.leaf leaf_adv350B3Span14_74_0)
    (.leaf leaf_adv350B3Span14_74_1)

private theorem support_adv350B3Span14_74 : ∀ j, ((model_adv350B3Span14_74.support j).witness).Valid supportGridAdverse375BLowerB3Span14N64 (37/27:ℚ) := by
  decide +kernel

private theorem leaf_adv350B3Span14_74_0_valid : leaf_adv350B3Span14_74_0.Valid model_adv350B3Span14_74 ((tailRatioRanges (1:ℚ)).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_74) (R:=(tailRatioRanges (1:ℚ)).bisect 2 false false) leaf_adv350B3Span14_74_0 (by decide +kernel)
private theorem leaf_adv350B3Span14_74_1_valid : leaf_adv350B3Span14_74_1.Valid model_adv350B3Span14_74 ((tailRatioRanges (1:ℚ)).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_74) (R:=(tailRatioRanges (1:ℚ)).bisect 2 false true) leaf_adv350B3Span14_74_1 (by decide +kernel)

private theorem valid_adv350B3Span14_74 : tree_adv350B3Span14_74.Valid model_adv350B3Span14_74 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_adv350B3Span14_74_0_valid,leaf_adv350B3Span14_74_1_valid⟩

theorem middlePrimal_replay_adv350B3Span14_74 (p : ℝ) (hpa : (73/20 : ℝ)≤p) (hpb : p≤(37/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![true,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B3Span14_74.orders model_adv350B3Span14_74.signs := by
    simpa only [model_adv350B3Span14_74,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B3Span14_74.orders model_adv350B3Span14_74.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B3Span14_74.orders model_adv350B3Span14_74.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B3Span14_74.caps j).Valid (73/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B3Span14_73_1_valid
    · exact cap_adv350B3Span14_74_1_valid
    · exact cap_adv350B3Span14_73_3_valid
  have hExtra : model_adv350B3Span14_74.extra.eval (chartPoint p X)≤model_adv350B3Span14_74.extra.bound := by
    simp only [model_adv350B3Span14_74,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B3Span14_74.signs i (model_adv350B3Span14_74.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B3Span14_74 p (73/20 : ℝ) (37/10:ℚ) (37/27:ℚ) supportGridAdverse375BLowerB3Span14N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB3Span14N64,support_adv350B3Span14_74,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B3Span14_74 valid_adv350B3Span14_74
private def cap_adv350B3Span14_75_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000037817/10000000000000:ℚ),(20913271/100000000:ℚ),(2122099/50000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_75_3_valid : cap_adv350B3Span14_75_3.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_75_3) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B3Span14_75 : ChartReplay 64 29 5 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB3Span14N64 (by decide) (37/27:ℚ) 2999947102465151261213668522752591454280849619653244950210621384889203607575463449168075602276110420177784325420110076777562273601939567571755870860642447415579863677801289412319254424802684519224274045360439449178115916451299181248241520159800900987494272838900660403767906652388233109882625567254202241673097942183139104107622842435877758612507464337922522272037606818617581720839880358957697356037208657219366323717539084748628566903666801645591079186844428629543046813827739750151400460734424715412622608625590703462606335746487555295934846087729420829224858521191557702209837534673086238674346452815919415515336517271865287828547044053417167603489419099154817184868581058708641846970535959402895076577186923815489754273067731899175533974778087615 j.val
  caps := ![cap_adv350B3Span14_73_0,cap_adv350B3Span14_73_4,cap_adv350B3Span14_74_1,cap_adv350B3Span14_75_3,cap_adv350B3Span14_73_5]
  extra := asRow 0 0

private def leaf_adv350B3Span14_75_0 : ReplayLeaf 29 5 := (decodeReplayLeaf 16 4324509817408332289014875899465627421301662213592737788738678402848485054294887032342642656816367776508893815524780822372831111818691065832638579523034344023776589087043354262390223789666404997052210821969798115413566680085838495000591559038832770 (-6226035538777281/1250000000000000:ℚ) true)
private def leaf_adv350B3Span14_75_1 : ReplayLeaf 29 5 := (decodeReplayLeaf 16 4174947451837680772846251105693512258658869689188921355851314172709758600043913611237862825917456385460673861346200810959416711336715053496799198056521189726705334623336756060912556124795276006631723582896949763252232579379703054895968881927934082 (-150267734426450109/31250000000000000:ℚ) true)
private def leaf_adv350B3Span14_75_2 : ReplayLeaf 29 5 := (decodeReplayLeaf 16 4242135537375290122173566616000971765230039232033827307135195728115615027708551253868697438533612381754568804865497064292255816259893834767712258015485063705730572618113791090443798821846091951618360861379895043515582950949831968386095370708746370 (-2442976213626576237/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_75_3 : ReplayLeaf 29 5 := (decodeReplayLeaf 16 4081558731979569638625908484826535348923182669754139027337846314314019498249632750825110342223550474511403030759191961571335503331842950589045157456872029953300516653446599221091492063948213843128893385594741940048925039445206049770854053875990658 (-2350502719766245697253/500000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_75_4 : ReplayLeaf 29 5 := (decodeReplayLeaf 16 4281284491987982715498699561568934013710768806661327140592809852649736298440599076313353196368806221654326571365285503064459052867342103123970314589997220767198393834656377488450441632958558647160316392303473179323330260238651765723087214090899586 (-493104301780985949/100000000000000000:ℚ) true)

private def tree_adv350B3Span14_75 : ChartTree 29 5 :=
  .split 1 true
    (.split 2 true
      (.split 1 false
        (.split 2 false
          (.leaf leaf_adv350B3Span14_75_0)
          (.leaf leaf_adv350B3Span14_75_1))
        (.leaf leaf_adv350B3Span14_75_2))
      (.leaf leaf_adv350B3Span14_75_3))
    (.leaf leaf_adv350B3Span14_75_4)

private theorem support_adv350B3Span14_75 : ∀ j, ((model_adv350B3Span14_75.support j).witness).Valid supportGridAdverse375BLowerB3Span14N64 (37/27:ℚ) := by
  decide +kernel

private theorem leaf_adv350B3Span14_75_0_valid : leaf_adv350B3Span14_75_0.Valid model_adv350B3Span14_75 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_75) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false) leaf_adv350B3Span14_75_0 (by decide +kernel)
private theorem leaf_adv350B3Span14_75_1_valid : leaf_adv350B3Span14_75_1.Valid model_adv350B3Span14_75 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_75) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_adv350B3Span14_75_1 (by decide +kernel)
private theorem leaf_adv350B3Span14_75_2_valid : leaf_adv350B3Span14_75_2.Valid model_adv350B3Span14_75 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_75) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_adv350B3Span14_75_2 (by decide +kernel)
private theorem leaf_adv350B3Span14_75_3_valid : leaf_adv350B3Span14_75_3.Valid model_adv350B3Span14_75 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_75) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) leaf_adv350B3Span14_75_3 (by decide +kernel)
private theorem leaf_adv350B3Span14_75_4_valid : leaf_adv350B3Span14_75_4.Valid model_adv350B3Span14_75 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_75) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B3Span14_75_4 (by decide +kernel)

private theorem valid_adv350B3Span14_75 : tree_adv350B3Span14_75.Valid model_adv350B3Span14_75 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350B3Span14_75_0_valid,leaf_adv350B3Span14_75_1_valid⟩,leaf_adv350B3Span14_75_2_valid⟩,leaf_adv350B3Span14_75_3_valid⟩,leaf_adv350B3Span14_75_4_valid⟩

theorem middlePrimal_replay_adv350B3Span14_75 (p : ℝ) (hpa : (73/20 : ℝ)≤p) (hpb : p≤(37/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![true,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B3Span14_75.orders model_adv350B3Span14_75.signs := by
    simpa only [model_adv350B3Span14_75,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B3Span14_75.orders model_adv350B3Span14_75.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B3Span14_75.orders model_adv350B3Span14_75.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B3Span14_75.caps j).Valid (73/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B3Span14_73_0_valid
    · exact cap_adv350B3Span14_73_4_valid
    · exact cap_adv350B3Span14_74_1_valid
    · exact cap_adv350B3Span14_75_3_valid
    · exact cap_adv350B3Span14_73_5_valid
  have hExtra : model_adv350B3Span14_75.extra.eval (chartPoint p X)≤model_adv350B3Span14_75.extra.bound := by
    simp only [model_adv350B3Span14_75,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B3Span14_75.signs i (model_adv350B3Span14_75.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B3Span14_75 p (73/20 : ℝ) (37/10:ℚ) (37/27:ℚ) supportGridAdverse375BLowerB3Span14N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB3Span14N64,support_adv350B3Span14_75,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B3Span14_75 valid_adv350B3Span14_75
private def cap_adv350B3Span14_76_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000005423/5000000000000:ℚ),(27753/4000000:ℚ),(27753/4000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_76_1_valid : cap_adv350B3Span14_76_1.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_76_1) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(31728609233/5000000000000:ℚ)⟩,⟨(31728609233/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31728609233/5000000000000:ℚ),(31728609233/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_76_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000021053/10000000000000:ℚ),(27753/4000000:ℚ),(2122099/50000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_76_2_valid : cap_adv350B3Span14_76_2.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_76_2) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(31728609233/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31728609233/5000000000000:ℚ),(31864015683/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_76_3 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9822481371053/10000000000000:ℚ),(7794571/100000000:ℚ),(21583/3125000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_76_3_valid : cap_adv350B3Span14_76_3.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_76_3) (p:=(73/20:ℚ)) (caps:=![⟨(31728609233/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31728609233/5000000000000:ℚ),(31728609233/5000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31728609233/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_76_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000021053/10000000000000:ℚ),(2122099/50000000:ℚ),(27753/4000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_76_4_valid : cap_adv350B3Span14_76_4.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_76_4) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(31728609233/5000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31728609233/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_76_5 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9822481385481/10000000000000:ℚ),(7794571/100000000:ℚ),(1056369/25000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_76_5_valid : cap_adv350B3Span14_76_5.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_76_5) (p:=(73/20:ℚ)) (caps:=![⟨(31728609233/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31728609233/5000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_76_6 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9822481385481/10000000000000:ℚ),(1056369/25000000:ℚ),(7794571/100000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_76_6_valid : cap_adv350B3Span14_76_6.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_76_6) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(31728609233/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31728609233/5000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_76_12 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6797200600637/10000000000000:ℚ),(36161373/100000000:ℚ),(36161373/100000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_76_12_valid : cap_adv350B3Span14_76_12.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_76_12) (p:=(73/20:ℚ)) (caps:=![⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B3Span14_76 : ChartReplay 64 109 13 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB3Span14N64 (by decide) (37/27:ℚ) 40771332023441397128062746323828659363121598333233832233422686608569714171006298169964640057228870331071401697909998536499996836952793273722221721981571444412574347392553680168886473479213201012232101955053915660343858853896331864158406743257622493711308605366302177270002848802107225960617009241815206633921854192419955720701027605855287958887353907351498036686265227911791732981746611081577018782854781829088332175606246834239136619644693995219463951941387095329911834726058165035500302765473107126736872579120606054950821794896961109356264869038150905156250834623373948761339845881729417907887885777020466678272225864430173100948838176168185330181392848945242852255276224223083699602718326052765707273267520672465257763456034734181379939521658810782965997595693091894037541618995810481380212933001443079222090358089617639285694720829336384242716399676325632408257795275469593658893991802982842201388828682536531542104156561807560698335521887950652099529851904793806726497577247044721260470369183973148342196077933957063825030051109521279173621567542773064404559783690216873250002564612869095380321947762467655619360853738102730251189671828698808953175324884618420536673031548598602648730669121223051204985185506893693362571300022369220097478787867969437729579060314394494444847097317353938931877784846333182878047155176233017949131918482468543895850021047058193603835265474433951143758213113249673965710704790039189001000171450879155424026680148263492053521807241884181278443723315461069915865137945793154710612968074701309853535051206912613906518900487667986753963928918452632036497412973206974175207787562992599442742629691784879576851990360816677976009077010617604688215214701804106376899126492427742709961535200977729211522274648106683847620827460842269753401975590844958690658553050556335589253722684077854897482717420636423201425348023650449498501984672112048719767330169166009238904303412424719669032453776439533368293309126553411330877071518007157166283127851206022121631417952512879273342383518872036905596993534905484072444456257606114162351880327419306409086791569086323858560755551993627203667971230313754618866151382082038375204914277949774502629885454127541725628719999011322817165836314987413514009329445399742892901990288339754869865908229182474522753448826793298814669664540339259969931125120414962569793172735853814894761653978856166279744781161951250588276447422388317311947771738904712780014525877349354148176450686449656800449084882244004350438711346960176301125111627616250669388563884706781231848275764969105058359093529644476403027435942628534784962757841909197113127526734035933893254493844334465123526916392227445928303811120227270286224061550868744535841029628777312550490508012086342930677414924071130914959191402786593276060540375105217196757792315606596664236701639907132214366262726684237 j.val
  caps := ![cap_adv350B3Span14_73_0,cap_adv350B3Span14_76_1,cap_adv350B3Span14_76_2,cap_adv350B3Span14_76_3,cap_adv350B3Span14_76_4,cap_adv350B3Span14_76_5,cap_adv350B3Span14_76_6,cap_adv350B3Span14_73_4,cap_adv350B3Span14_73_5,cap_adv350B3Span14_73_2,cap_adv350B3Span14_74_1,cap_adv350B3Span14_73_1,cap_adv350B3Span14_76_12]
  extra := asRow 0 0

private def leaf_adv350B3Span14_76_0 : ReplayLeaf 109 13 := (decodeReplayLeaf 16 4323169546507323883035811386856093316001369662879475102744777756694138024473560037573410134469249743812287149505447985386722597109584451919368251157922392254613220022556859848179710711982133877587459433797075550131942514459153369160248902882566272 (-155602648228380933/31250000000000000:ℚ) true)
private def leaf_adv350B3Span14_76_1 : ReplayLeaf 109 13 := (decodeReplayLeaf 16 4304670286528279107608696665189755779513076489668088663480643099023914347103551631316422146802317256079418776414817743173001458548937301247508178399544208198064565265006037470367554980067301414329199605385359015261417586395159580399806472881086592 (-1239494484332992989/250000000000000000:ℚ) true)
private def leaf_adv350B3Span14_76_2 : ReplayLeaf 109 13 := (decodeReplayLeaf 16 4293730783724786522331306753222925875011593443184394197768264064652395618325478723179468701295398542780457287928140290780268281436497331655448559067951873288608508920426882753721874381235173452564248673611524315762430074361438039386359044180508800 (-77271535458446271/15625000000000000:ℚ) true)
private def leaf_adv350B3Span14_76_3 : ReplayLeaf 109 13 := (decodeReplayLeaf 16 4293563979176239294224335357851527879945810191451778154630263734313979288844297028263152823130222803297968472525718356044712422029720256044195116018297465525700700502791824665591098893614508967180901490506931185784402875598734941836357304011554944 (-247259302154769339/50000000000000000:ℚ) true)
private def leaf_adv350B3Span14_76_4 : ReplayLeaf 109 13 := (decodeReplayLeaf 16 3953980888134918081982095791462457706464041326436173325595760108337663823885226490106678854487566434634415339760636921267864877039521967514832682580936517010632192486429854912351658608656570018260306721145189558908617305681773005807311045002653824 (-2277032711074568499/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_76_5 : ReplayLeaf 109 13 := (decodeReplayLeaf 16 3535830770973208946892217645877178560063827393589272294176245003832702455227365502933992681882634996505380225447985573586400137158719785588084920680483731987642318442482987487731009144521962116710906151509010068256231639631912736631181134500671618 (-40724538332963457/10000000000000000:ℚ) true)
private def leaf_adv350B3Span14_76_6 : ReplayLeaf 109 13 := (decodeReplayLeaf 16 4115800080063525892051697444901118485114742806680367942707116177190316390683330422091984320963085955891294959421953693717446257247816936425730338065336412767624791505939224899144369149580113634772391007865859937877772112580571332225889168433741958 (-1185110849406583231929/250000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_76_7 : ReplayLeaf 109 13 := (decodeReplayLeaf 16 4248427095508957489704481513822079399564093307662319585489979056983674227806567835806233291785612317477417234682964688345209050434875542752899898941654648044823223396551399390142718961490561635491056911393999815135564248386459490264869381511839874 (-2446599445244694429/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_76_8 : ReplayLeaf 109 13 := (decodeReplayLeaf 16 4275987223365824953306729287164414025872192943730923096841064589379761897693644383428310390767542888904319170271392286246116962183462154366662221303739748380557232866094215730938584022588889967809015129065492904096794038633407677430465404739059842 (-2462470911680864313/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_76_9 : ReplayLeaf 109 13 := (decodeReplayLeaf 16 4092826999150921478017484706340397949936839956949566100902279477330128859195058651746684589239528428186072962409687101312788970253310892658429477192477566122240848870724123560182918938958278997438849584176652337825045434675278788742958609577713794 (-300184045297584201/62500000000000000:ℚ) true)
private def leaf_adv350B3Span14_76_10 : ReplayLeaf 109 13 := (decodeReplayLeaf 16 3638744619214030296698717222227180891291753635678417865388758200852907211274825302053184774101927537404559678545994988068486166161035217662441916401025668715504934546471193658070407772036332721999507890738633617066326102820493602186614767872606338 (-23923089396983169/5000000000000000:ℚ) true)
private def leaf_adv350B3Span14_76_11 : ReplayLeaf 109 13 := (decodeReplayLeaf 16 4324715718400878361860111844048392855790623462971251041575213852747209739162953935152068607776914814572037300090785455997932987160669682744484634196526515897194544224784946799892721810757953106807624480734148038772134730580552706714120454519492738 (-1245266396789131971/250000000000000000:ℚ) true)
private def leaf_adv350B3Span14_76_12 : ReplayLeaf 109 13 := (decodeReplayLeaf 16 3980870802400485543601118242932997473400704732588614164951884957248285936265284020747100324099539419458559750344574724227331826191857228324312795103474977724870290578887718666164494550319714918082702445275720599687532918825541535615711288000196738 (-240085920831988701/50000000000000000:ℚ) true)
private def leaf_adv350B3Span14_76_13 : ReplayLeaf 109 13 := (decodeReplayLeaf 16 3553010988300317043999241287415224560114364294798467494880544298530757024044225958606396970739007717860784559145034990999652953437837520110649564239102377383213016758143928250369832489329765247681316056319309664331841809910288743983516260074291724 (-477855577950969729/100000000000000000:ℚ) true)
private def leaf_adv350B3Span14_76_14 : ReplayLeaf 109 13 := (decodeReplayLeaf 16 3958386987046893780478571413697573078771866190064542505707014463867081418909335562911810451888627726500555614163604451301627004373822253736063170353381704995694994120647409621640913512768355438006750147398794430762099558406103303575763678937682050 (-60107408008343062923/12500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_76_15 : ReplayLeaf 109 13 := (decodeReplayLeaf 16 3288730591704380116138669413809854295180076680158405092663144695826223789010120706338799152733180825551894422566618645992939456251504141689061346152261110289355243222937232474199858077277744510395779857406402143395055246817644341277468173166739980 (-2411143697299265103/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_76_16 : ReplayLeaf 109 13 := (decodeReplayLeaf 16 2392978549072856685700356799708728047258614061545333911868101251287852894237112014749253878510843187606372743461739352930963349234237095792426560867518097683267743705778408279172108098242203325217179239530832249710714898217546556914155000291500162 (-9908844223448637/2000000000000000:ℚ) true)
private def leaf_adv350B3Span14_76_17 : ReplayLeaf 109 13 := (decodeReplayLeaf 16 2096859347296379327219919106017244095160175608374858547956662697126416403493638263715456996670546985786870418267842754525809417789037436893208066186808848428421537862491315630595992247589867763814110760125774431991600687478481553138589943607099916 (-611382804999509230677/125000000000000000000:ℚ) true)

private def tree_adv350B3Span14_76 : ChartTree 109 13 :=
  .split 1 false
    (.split 2 false
      (.split 2 true
        (.split 1 true
          (.split 0 true
            (.split 0 false
              (.split 1 true
                (.split 2 false
                  (.split 1 false
                    (.leaf leaf_adv350B3Span14_76_0)
                    (.leaf leaf_adv350B3Span14_76_1))
                  (.leaf leaf_adv350B3Span14_76_2))
                (.leaf leaf_adv350B3Span14_76_3))
              (.leaf leaf_adv350B3Span14_76_4))
            (.leaf leaf_adv350B3Span14_76_5))
          (.leaf leaf_adv350B3Span14_76_6))
        (.leaf leaf_adv350B3Span14_76_7))
      (.split 2 true
        (.leaf leaf_adv350B3Span14_76_8)
        (.split 1 true
          (.leaf leaf_adv350B3Span14_76_9)
          (.leaf leaf_adv350B3Span14_76_10))))
    (.split 2 false
      (.split 1 true
        (.leaf leaf_adv350B3Span14_76_11)
        (.split 2 true
          (.leaf leaf_adv350B3Span14_76_12)
          (.leaf leaf_adv350B3Span14_76_13)))
      (.split 2 true
        (.split 1 true
          (.leaf leaf_adv350B3Span14_76_14)
          (.leaf leaf_adv350B3Span14_76_15))
        (.split 1 true
          (.leaf leaf_adv350B3Span14_76_16)
          (.leaf leaf_adv350B3Span14_76_17))))

private theorem support_adv350B3Span14_76 : ∀ j, ((model_adv350B3Span14_76.support j).witness).Valid supportGridAdverse375BLowerB3Span14N64 (37/27:ℚ) := by
  decide +kernel

private theorem leaf_adv350B3Span14_76_0_valid : leaf_adv350B3Span14_76_0.Valid model_adv350B3Span14_76 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_76) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false) leaf_adv350B3Span14_76_0 (by decide +kernel)
private theorem leaf_adv350B3Span14_76_1_valid : leaf_adv350B3Span14_76_1.Valid model_adv350B3Span14_76 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_76) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv350B3Span14_76_1 (by decide +kernel)
private theorem leaf_adv350B3Span14_76_2_valid : leaf_adv350B3Span14_76_2.Valid model_adv350B3Span14_76 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_76) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false true) leaf_adv350B3Span14_76_2 (by decide +kernel)
private theorem leaf_adv350B3Span14_76_3_valid : leaf_adv350B3Span14_76_3.Valid model_adv350B3Span14_76 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_76) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 true true) leaf_adv350B3Span14_76_3 (by decide +kernel)
private theorem leaf_adv350B3Span14_76_4_valid : leaf_adv350B3Span14_76_4.Valid model_adv350B3Span14_76 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_76) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false true) leaf_adv350B3Span14_76_4 (by decide +kernel)
private theorem leaf_adv350B3Span14_76_5_valid : leaf_adv350B3Span14_76_5.Valid model_adv350B3Span14_76 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_76) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true) leaf_adv350B3Span14_76_5 (by decide +kernel)
private theorem leaf_adv350B3Span14_76_6_valid : leaf_adv350B3Span14_76_6.Valid model_adv350B3Span14_76 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_76) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true true) leaf_adv350B3Span14_76_6 (by decide +kernel)
private theorem leaf_adv350B3Span14_76_7_valid : leaf_adv350B3Span14_76_7.Valid model_adv350B3Span14_76 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_76) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true true) leaf_adv350B3Span14_76_7 (by decide +kernel)
private theorem leaf_adv350B3Span14_76_8_valid : leaf_adv350B3Span14_76_8.Valid model_adv350B3Span14_76 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_76) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false) leaf_adv350B3Span14_76_8 (by decide +kernel)
private theorem leaf_adv350B3Span14_76_9_valid : leaf_adv350B3Span14_76_9.Valid model_adv350B3Span14_76 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_76) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false) leaf_adv350B3Span14_76_9 (by decide +kernel)
private theorem leaf_adv350B3Span14_76_10_valid : leaf_adv350B3Span14_76_10.Valid model_adv350B3Span14_76 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_76) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true true) leaf_adv350B3Span14_76_10 (by decide +kernel)
private theorem leaf_adv350B3Span14_76_11_valid : leaf_adv350B3Span14_76_11.Valid model_adv350B3Span14_76 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_76) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false) leaf_adv350B3Span14_76_11 (by decide +kernel)
private theorem leaf_adv350B3Span14_76_12_valid : leaf_adv350B3Span14_76_12.Valid model_adv350B3Span14_76 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_76) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false) leaf_adv350B3Span14_76_12 (by decide +kernel)
private theorem leaf_adv350B3Span14_76_13_valid : leaf_adv350B3Span14_76_13.Valid model_adv350B3Span14_76 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_76) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true) leaf_adv350B3Span14_76_13 (by decide +kernel)
private theorem leaf_adv350B3Span14_76_14_valid : leaf_adv350B3Span14_76_14.Valid model_adv350B3Span14_76 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_76) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true false) leaf_adv350B3Span14_76_14 (by decide +kernel)
private theorem leaf_adv350B3Span14_76_15_valid : leaf_adv350B3Span14_76_15.Valid model_adv350B3Span14_76 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_76) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true true) leaf_adv350B3Span14_76_15 (by decide +kernel)
private theorem leaf_adv350B3Span14_76_16_valid : leaf_adv350B3Span14_76_16.Valid model_adv350B3Span14_76 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_76) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false) leaf_adv350B3Span14_76_16 (by decide +kernel)
private theorem leaf_adv350B3Span14_76_17_valid : leaf_adv350B3Span14_76_17.Valid model_adv350B3Span14_76 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_76) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true) leaf_adv350B3Span14_76_17 (by decide +kernel)

private theorem valid_adv350B3Span14_76 : tree_adv350B3Span14_76.Valid model_adv350B3Span14_76 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv350B3Span14_76_0_valid,leaf_adv350B3Span14_76_1_valid⟩,leaf_adv350B3Span14_76_2_valid⟩,leaf_adv350B3Span14_76_3_valid⟩,leaf_adv350B3Span14_76_4_valid⟩,leaf_adv350B3Span14_76_5_valid⟩,leaf_adv350B3Span14_76_6_valid⟩,leaf_adv350B3Span14_76_7_valid⟩,⟨leaf_adv350B3Span14_76_8_valid,⟨leaf_adv350B3Span14_76_9_valid,leaf_adv350B3Span14_76_10_valid⟩⟩⟩,⟨⟨leaf_adv350B3Span14_76_11_valid,⟨leaf_adv350B3Span14_76_12_valid,leaf_adv350B3Span14_76_13_valid⟩⟩,⟨⟨leaf_adv350B3Span14_76_14_valid,leaf_adv350B3Span14_76_15_valid⟩,⟨leaf_adv350B3Span14_76_16_valid,leaf_adv350B3Span14_76_17_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350B3Span14_76 (p : ℝ) (hpa : (73/20 : ℝ)≤p) (hpb : p≤(37/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![true,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B3Span14_76.orders model_adv350B3Span14_76.signs := by
    simpa only [model_adv350B3Span14_76,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B3Span14_76.orders model_adv350B3Span14_76.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B3Span14_76.orders model_adv350B3Span14_76.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B3Span14_76.caps j).Valid (73/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B3Span14_73_0_valid
    · exact cap_adv350B3Span14_76_1_valid
    · exact cap_adv350B3Span14_76_2_valid
    · exact cap_adv350B3Span14_76_3_valid
    · exact cap_adv350B3Span14_76_4_valid
    · exact cap_adv350B3Span14_76_5_valid
    · exact cap_adv350B3Span14_76_6_valid
    · exact cap_adv350B3Span14_73_4_valid
    · exact cap_adv350B3Span14_73_5_valid
    · exact cap_adv350B3Span14_73_2_valid
    · exact cap_adv350B3Span14_74_1_valid
    · exact cap_adv350B3Span14_73_1_valid
    · exact cap_adv350B3Span14_76_12_valid
  have hExtra : model_adv350B3Span14_76.extra.eval (chartPoint p X)≤model_adv350B3Span14_76.extra.bound := by
    simp only [model_adv350B3Span14_76,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B3Span14_76.signs i (model_adv350B3Span14_76.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B3Span14_76 p (73/20 : ℝ) (37/10:ℚ) (37/27:ℚ) supportGridAdverse375BLowerB3Span14N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB3Span14N64,support_adv350B3Span14_76,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B3Span14_76 valid_adv350B3Span14_76
private def model_adv350B3Span14_77 : ChartReplay 64 20 4 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB3Span14N64 (by decide) (37/27:ℚ) 27226018579073469816347435333236144461879638529052830449836301136913794735876272356839643836003522780539729432212795502607925878748091588796494558410243523106470565415394788678754405339216208305704771622465365678456880834078994772163191577343076101088987361163529911874412020536530503599659129284366214475501064021583356452859866555251737673372897264427495751296463108482520852270916628999620882166147553411489219023717389144907342689335740243000890297253118374893601778943581320502142030173023875719609942861698129639 j.val
  caps := ![cap_adv350B3Span14_73_0,cap_adv350B3Span14_74_1,cap_adv350B3Span14_73_2,cap_adv350B3Span14_73_3]
  extra := asRow 0 0

private def leaf_adv350B3Span14_77_0 : ReplayLeaf 20 4 := (decodeReplayLeaf 16 4315001541390222460371733648308737859471916990032662686541935741529775681129325625625160642699354396197729877416121727430155139016238347570096458863761590983074528343493764769759369375267143045079840855009008267060197497705384196752308063863079424 (-1242469305796241459877/250000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_77_1 : ReplayLeaf 20 4 := (decodeReplayLeaf 16 3989058811560885865373848660432397794396939215556171338639574965385041193536179909309207757170769928650232947917117569651198585050427411800236597960445048425022187435657001427657942335745046278088146885928897616954298845481089989271839006971912449 (-1148616752382220458087/250000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_77_2 : ReplayLeaf 20 4 := (decodeReplayLeaf 16 4159606799039173243696569542110015413077910903402540787990242277508075190249852248173464976424474315314394218035472165838707589933148452537513907823132530868585357080666781299856539077918068695338192348739109905744208042262226556779492714870849664 (-2395449278189140371/500000000000000000:ℚ) true)

private def tree_adv350B3Span14_77 : ChartTree 20 4 :=
  .split 1 false
    (.split 1 true
      (.leaf leaf_adv350B3Span14_77_0)
      (.leaf leaf_adv350B3Span14_77_1))
    (.leaf leaf_adv350B3Span14_77_2)

private theorem support_adv350B3Span14_77 : ∀ j, ((model_adv350B3Span14_77.support j).witness).Valid supportGridAdverse375BLowerB3Span14N64 (37/27:ℚ) := by
  decide +kernel

private theorem leaf_adv350B3Span14_77_0_valid : leaf_adv350B3Span14_77_0.Valid model_adv350B3Span14_77 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_77) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 1 true false) leaf_adv350B3Span14_77_0 (by decide +kernel)
private theorem leaf_adv350B3Span14_77_1_valid : leaf_adv350B3Span14_77_1.Valid model_adv350B3Span14_77 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_77) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 1 true true) leaf_adv350B3Span14_77_1 (by decide +kernel)
private theorem leaf_adv350B3Span14_77_2_valid : leaf_adv350B3Span14_77_2.Valid model_adv350B3Span14_77 ((tailRatioRanges (1:ℚ)).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_77) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false true) leaf_adv350B3Span14_77_2 (by decide +kernel)

private theorem valid_adv350B3Span14_77 : tree_adv350B3Span14_77.Valid model_adv350B3Span14_77 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv350B3Span14_77_0_valid,leaf_adv350B3Span14_77_1_valid⟩,leaf_adv350B3Span14_77_2_valid⟩

theorem middlePrimal_replay_adv350B3Span14_77 (p : ℝ) (hpa : (73/20 : ℝ)≤p) (hpb : p≤(37/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![true,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B3Span14_77.orders model_adv350B3Span14_77.signs := by
    simpa only [model_adv350B3Span14_77,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B3Span14_77.orders model_adv350B3Span14_77.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B3Span14_77.orders model_adv350B3Span14_77.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B3Span14_77.caps j).Valid (73/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B3Span14_73_0_valid
    · exact cap_adv350B3Span14_74_1_valid
    · exact cap_adv350B3Span14_73_2_valid
    · exact cap_adv350B3Span14_73_3_valid
  have hExtra : model_adv350B3Span14_77.extra.eval (chartPoint p X)≤model_adv350B3Span14_77.extra.bound := by
    simp only [model_adv350B3Span14_77,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B3Span14_77.signs i (model_adv350B3Span14_77.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B3Span14_77 p (73/20 : ℝ) (37/10:ℚ) (37/27:ℚ) supportGridAdverse375BLowerB3Span14N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB3Span14N64,support_adv350B3Span14_77,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B3Span14_77 valid_adv350B3Span14_77
private def model_adv350B3Span14_78 : ChartReplay 64 22 6 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB3Span14N64 (by decide) (37/27:ℚ) 168335961606055515786985929279196926899240825030483436384271628872906985898245562769726438359732872602155550947594324473691930569246484305491790923069434218046627814035923491574015607579068631904764407360812169175876638432979473120669040370483188993522815736061558025731306752845412218530329654954315236406243926707831274435035986611774176915955982156700665519854875253106294044745854805915152573364052779926150532539941347021261084718730417006149588989911483817613895142584518386452720492502686021511644558603070759522604426981504642616535897441797450979088993475976935 j.val
  caps := ![cap_adv350B3Span14_73_0,cap_adv350B3Span14_73_2,cap_adv350B3Span14_73_3,cap_adv350B3Span14_74_1,cap_adv350B3Span14_73_4,cap_adv350B3Span14_73_5]
  extra := asRow 0 0

private def leaf_adv350B3Span14_78_0 : ReplayLeaf 22 6 := (decodeReplayLeaf 16 4314943430686316876374131001839133588469956653926767947296783771138962746322612047509535317664448538318103773145992095021761981879061930458924572608989831214934119816221195630679157898417334347036763985909225611750460341948430673130332636465103104 (-2484905111608622643/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_78_1 : ReplayLeaf 22 6 := (decodeReplayLeaf 16 3996252270740462711256267289861334651489936272951426054225265334425981794327609195805317348092481370856090047548704008791018022019081005211832092540371160954822606016356479639915724822491247913867629089238006127364134692596719180090699181273739394 (-460275217565715633/100000000000000000:ℚ) true)
private def leaf_adv350B3Span14_78_2 : ReplayLeaf 22 6 := (decodeReplayLeaf 16 4096655012467884186447560349096865800891447445113614379940351179449148792274180466490795967800421295916715751642933695010382683975820787477904616429186808644449722477182402679672540327667256139400460458724738865512380246848575273790293335083585664 (-2359196366205251421/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_78_3 : ReplayLeaf 22 6 := (decodeReplayLeaf 16 4254667783985642867845945380695124650222367457202798562979772207269575063627570519460930175637101450618144343732617573364382633735045704719622422219534178776593099491339880597290046578332504670145240711356630726258658540619200303340955597219704964 (-2450193337553648523/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_78_4 : ReplayLeaf 22 6 := (decodeReplayLeaf 16 4250919135668588994998949302611670442998781928623324441117917475997306252202151373385980388487826149631774961587966056290300175928281481681491269861931628252484120685685034506086124429737734282967260442482381950622979047614826154564576655471571082 (-2448034611881391579/500000000000000000:ℚ) true)

private def tree_adv350B3Span14_78 : ChartTree 22 6 :=
  .split 2 true
    (.split 2 false
      (.split 0 false
        (.split 0 true
          (.leaf leaf_adv350B3Span14_78_0)
          (.leaf leaf_adv350B3Span14_78_1))
        (.leaf leaf_adv350B3Span14_78_2))
      (.leaf leaf_adv350B3Span14_78_3))
    (.leaf leaf_adv350B3Span14_78_4)

private theorem support_adv350B3Span14_78 : ∀ j, ((model_adv350B3Span14_78.support j).witness).Valid supportGridAdverse375BLowerB3Span14N64 (37/27:ℚ) := by
  decide +kernel

private theorem leaf_adv350B3Span14_78_0_valid : leaf_adv350B3Span14_78_0.Valid model_adv350B3Span14_78 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_78) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false) leaf_adv350B3Span14_78_0 (by decide +kernel)
private theorem leaf_adv350B3Span14_78_1_valid : leaf_adv350B3Span14_78_1.Valid model_adv350B3Span14_78 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_78) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true true) leaf_adv350B3Span14_78_1 (by decide +kernel)
private theorem leaf_adv350B3Span14_78_2_valid : leaf_adv350B3Span14_78_2.Valid model_adv350B3Span14_78 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_78) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false true) leaf_adv350B3Span14_78_2 (by decide +kernel)
private theorem leaf_adv350B3Span14_78_3_valid : leaf_adv350B3Span14_78_3.Valid model_adv350B3Span14_78 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_78) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) leaf_adv350B3Span14_78_3 (by decide +kernel)
private theorem leaf_adv350B3Span14_78_4_valid : leaf_adv350B3Span14_78_4.Valid model_adv350B3Span14_78 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_78) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv350B3Span14_78_4 (by decide +kernel)

private theorem valid_adv350B3Span14_78 : tree_adv350B3Span14_78.Valid model_adv350B3Span14_78 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350B3Span14_78_0_valid,leaf_adv350B3Span14_78_1_valid⟩,leaf_adv350B3Span14_78_2_valid⟩,leaf_adv350B3Span14_78_3_valid⟩,leaf_adv350B3Span14_78_4_valid⟩

theorem middlePrimal_replay_adv350B3Span14_78 (p : ℝ) (hpa : (73/20 : ℝ)≤p) (hpb : p≤(37/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B3Span14_78.orders model_adv350B3Span14_78.signs := by
    simpa only [model_adv350B3Span14_78,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B3Span14_78.orders model_adv350B3Span14_78.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B3Span14_78.orders model_adv350B3Span14_78.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B3Span14_78.caps j).Valid (73/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B3Span14_73_0_valid
    · exact cap_adv350B3Span14_73_2_valid
    · exact cap_adv350B3Span14_73_3_valid
    · exact cap_adv350B3Span14_74_1_valid
    · exact cap_adv350B3Span14_73_4_valid
    · exact cap_adv350B3Span14_73_5_valid
  have hExtra : model_adv350B3Span14_78.extra.eval (chartPoint p X)≤model_adv350B3Span14_78.extra.bound := by
    simp only [model_adv350B3Span14_78,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B3Span14_78.signs i (model_adv350B3Span14_78.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B3Span14_78 p (73/20 : ℝ) (37/10:ℚ) (37/27:ℚ) supportGridAdverse375BLowerB3Span14N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB3Span14N64,support_adv350B3Span14_78,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B3Span14_78 valid_adv350B3Span14_78

private def model_adv350B3Span14_79 : ChartReplay 64 5 0 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB3Span14N64 (by decide) (37/27:ℚ) 807528063997289754993278725154977703143602596756132014936153430911519376137324723901182966806666615973563919205791318690152950044 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350B3Span14_79_0 : ReplayLeaf 5 0 := (decodeReplayLeaf 15 956916756665414635781498341165936831390328365696322451636678067104320953088681856495960572427862720854710683354115383786475874183533896685293099902950190995682540270208653434924022588083552474016698621510960041646052135609023324194 (-620452646427496522143/125000000000000000000:ℚ) true)

private def tree_adv350B3Span14_79 : ChartTree 5 0 :=
  .leaf leaf_adv350B3Span14_79_0

private theorem support_adv350B3Span14_79 : ∀ j, ((model_adv350B3Span14_79.support j).witness).Valid supportGridAdverse375BLowerB3Span14N64 (37/27:ℚ) := by
  decide +kernel

private theorem leaf_adv350B3Span14_79_0_valid : leaf_adv350B3Span14_79_0.Valid model_adv350B3Span14_79 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_79) (R:=tailRatioRanges (1:ℚ)) leaf_adv350B3Span14_79_0 (by decide +kernel)

private theorem valid_adv350B3Span14_79 : tree_adv350B3Span14_79.Valid model_adv350B3Span14_79 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350B3Span14_79_0_valid

theorem middlePrimal_replay_adv350B3Span14_79 (p : ℝ) (hpa : (73/20 : ℝ)≤p) (hpb : p≤(37/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B3Span14_79.orders model_adv350B3Span14_79.signs := by
    simpa only [model_adv350B3Span14_79,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B3Span14_79.orders model_adv350B3Span14_79.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B3Span14_79.orders model_adv350B3Span14_79.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B3Span14_79.caps j).Valid (73/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350B3Span14_79.extra.eval (chartPoint p X)≤model_adv350B3Span14_79.extra.bound := by
    simp only [model_adv350B3Span14_79,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B3Span14_79.signs i (model_adv350B3Span14_79.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B3Span14_79 p (73/20 : ℝ) (37/10:ℚ) (37/27:ℚ) supportGridAdverse375BLowerB3Span14N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB3Span14N64,support_adv350B3Span14_79,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B3Span14_79 valid_adv350B3Span14_79

private def model_adv350B3Span14_80 : ChartReplay 64 6 0 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB3Span14N64 (by decide) (37/27:ℚ) 44410600437973373225451626904813303320807029771535048319007445302808550680033846509835440771204908657426732696099861481756098864885353238068890876508481820 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350B3Span14_80_0 : ReplayLeaf 6 0 := (decodeReplayLeaf 16 4305730787339352374870794275464184344728483066832459443587816359811834100442732674398816768372502680634467116694780852962152222050270386622637621879460634106039888094733929860962536066937757107691826809291421426269513118178385136149700577355157538 (-49591994262079653/10000000000000000:ℚ) true)

private def tree_adv350B3Span14_80 : ChartTree 6 0 :=
  .leaf leaf_adv350B3Span14_80_0

private theorem support_adv350B3Span14_80 : ∀ j, ((model_adv350B3Span14_80.support j).witness).Valid supportGridAdverse375BLowerB3Span14N64 (37/27:ℚ) := by
  decide +kernel

private theorem leaf_adv350B3Span14_80_0_valid : leaf_adv350B3Span14_80_0.Valid model_adv350B3Span14_80 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_80) (R:=tailRatioRanges (1:ℚ)) leaf_adv350B3Span14_80_0 (by decide +kernel)

private theorem valid_adv350B3Span14_80 : tree_adv350B3Span14_80.Valid model_adv350B3Span14_80 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350B3Span14_80_0_valid

theorem middlePrimal_replay_adv350B3Span14_80 (p : ℝ) (hpa : (73/20 : ℝ)≤p) (hpb : p≤(37/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B3Span14_80.orders model_adv350B3Span14_80.signs := by
    simpa only [model_adv350B3Span14_80,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B3Span14_80.orders model_adv350B3Span14_80.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B3Span14_80.orders model_adv350B3Span14_80.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B3Span14_80.caps j).Valid (73/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350B3Span14_80.extra.eval (chartPoint p X)≤model_adv350B3Span14_80.extra.bound := by
    simp only [model_adv350B3Span14_80,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B3Span14_80.signs i (model_adv350B3Span14_80.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B3Span14_80 p (73/20 : ℝ) (37/10:ℚ) (37/27:ℚ) supportGridAdverse375BLowerB3Span14N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB3Span14N64,support_adv350B3Span14_80,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B3Span14_80 valid_adv350B3Span14_80
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (73/20 : ℝ)≤p) (hb : p≤(37/10 : ℝ))
    (i : Fin 8) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 8 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]]]
    let S : Fin 8 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![true,false,true]],![![true,true,true],![true,false,false],![false,false,true]],![![true,true,true],![true,false,false],![true,true,false]],![![true,true,true],![true,false,false],![true,false,false]],![![true,true,true],![true,false,false],![false,true,false]],![![true,true,true],![false,false,false],![true,false,true]],![![true,true,true],![false,false,false],![false,true,true]],![![true,true,true],![false,false,false],![false,false,true]]]
    OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B3Span14_73 p ha hb X h
  · exact middlePrimal_replay_adv350B3Span14_74 p ha hb X h
  · exact middlePrimal_replay_adv350B3Span14_75 p ha hb X h
  · exact middlePrimal_replay_adv350B3Span14_76 p ha hb X h
  · exact middlePrimal_replay_adv350B3Span14_77 p ha hb X h
  · exact middlePrimal_replay_adv350B3Span14_78 p ha hb X h
  · exact middlePrimal_replay_adv350B3Span14_79 p ha hb X h
  · exact middlePrimal_replay_adv350B3Span14_80 p ha hb X h

#print axioms solution
