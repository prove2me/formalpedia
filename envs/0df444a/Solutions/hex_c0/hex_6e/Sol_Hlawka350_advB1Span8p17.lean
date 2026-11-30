-- Prove2me | solution 1 for Hlawka350.advB1Span8p17
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:12:51.350643+00:00
-- url     : https://prove2.me/submissions/af66cd9d-a93b-4517-ab22-9f219e33db95

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLowerB1Span8N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10216994161888, 10216994161891), (10435276160345, 10435276160348), (10654833951583, 10654833951586),
  (10875655783062, 10875655783065), (11097730182258, 11097730182261), (11321045946013, 11321045946016), (11545592130443, 11545592130446),
  (11771358041364, 11771358041367), (11998333225189, 11998333225192), (12226507460289, 12226507460292), (12455870748772, 12455870748775),
  (12686413308658, 12686413308661), (12918125566432, 12918125566435), (13150998149940, 13150998149943), (13385021881624, 13385021881627),
  (13620187772061, 13620187772064), (13856487013800, 13856487013803), (14093910975466, 14093910975469), (14332451196135, 14332451196138),
  (14572099379949, 14572099379952), (14812847390963, 14812847390966), (15054687248215, 15054687248218), (15297611120997, 15297611121000),
  (15541611324335, 15541611324338), (15786680314642, 15786680314645), (16032810685556, 16032810685559), (16279995163943, 16279995163946),
  (16528226606060, 16528226606063), (16777497993866, 16777497993869), (17027802431485, 17027802431488), (17279133141793, 17279133141796),
  (17531483463147, 17531483463150), (17784846846230, 17784846846233), (18039216851017, 18039216851020), (18294587143849, 18294587143852),
  (18550951494624, 18550951494627), (18808303774077, 18808303774080), (19066637951166, 19066637951169), (19325948090550, 19325948090553),
  (19586228350152, 19586228350155), (19847472978808, 19847472978811), (20109676314003, 20109676314006), (20372832779674, 20372832779677),
  (20636936884098, 20636936884101), (20901983217843, 20901983217846), (21167966451787, 21167966451790), (21434881335213, 21434881335216),
  (21702722693950, 21702722693953), (21971485428588, 21971485428591), (22241164512742, 22241164512745), (22511754991375, 22511754991378),
  (22783251979169, 22783251979172), (23055650658958, 23055650658961), (23328946280192, 23328946280195), (23603134157469, 23603134157472),
  (23878209669089, 23878209669092), (24154168255673, 24154168255676), (24431005418811, 24431005418814), (24708716719748, 24708716719751),
  (24987297778122, 24987297778125), (25266744270722, 25266744270725), (25547051930295, 25547051930298), (25828216544385, 25828216544388),
  (26110233954195, 26110233954198)
]

def supportGridAdverse375BLowerB1Span8N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLowerB1Span8N64[i.val]!⟩

theorem supportGridValidAdverse375BLowerB1Span8N64 : supportGridAdverse375BLowerB1Span8N64.Valid (18/13:ℚ) (18/13:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (71/20 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (43123633421/200000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (183852673621/1250000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (243123633421/200000000000 : ℝ) ^ (71/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(243123633421/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(71/20:ℚ)) ⟨243123633421, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6813501530009/5000000000000 : ℝ) ^ (71/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6813501530009/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(71/20:ℚ)) ⟨6813501530009, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (71/20 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(25843/20000:ℚ),(257049/125000:ℚ),(733837/1000000:ℚ),(43123633421/200000000000:ℚ),(183852673621/1250000000000:ℚ)⟩
private def cap_adv350B1Span8_38_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(400000000543/400000000000:ℚ),(4669327/100000000:ℚ),(4669327/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_38_0_valid : cap_adv350B1Span8_38_0.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_38_0) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_38_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(21561817/100000000:ℚ),(21561817/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_38_1_valid : cap_adv350B1Span8_38_1.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_38_1) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_38_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4155375536371/5000000000000:ℚ),(4412459/100000000:ℚ),(19227153/50000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_38_2_valid : cap_adv350B1Span8_38_2.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_38_2) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_38_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(400000000543/400000000000:ℚ),(4669327/100000000:ℚ),(21561817/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_38_3_valid : cap_adv350B1Span8_38_3.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_38_3) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_38_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(166215021421/200000000000:ℚ),(19227153/50000000:ℚ),(4133411/20000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_38_4_valid : cap_adv350B1Span8_38_4.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_38_4) (p:=(71/20:ℚ)) (caps:=![⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B1Span8_38 : ChartReplay 64 20 5 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB1Span8N64 (by decide) (18/13:ℚ) 9213442156670956985522352543575404399150276060534538378965208212599608384709412134007677767885250956575027427346789565914036829347348859171662793786414288796173937174502706538704567451288706303178908979198517865686278297075560639810201611752119736086241990057455167708555852216541647872519436542302011021417364951895333532652431016197914391224564689110842041881548535132525790117127207550103167358788502739661369291944899603984890904804866420531069762686250776759879847447313332897204456806539324873243124372466568099 j.val
  caps := ![cap_adv350B1Span8_38_0,cap_adv350B1Span8_38_1,cap_adv350B1Span8_38_2,cap_adv350B1Span8_38_3,cap_adv350B1Span8_38_4]
  extra := asRow 0 0

private def leaf_adv350B1Span8_38_0 : ReplayLeaf 20 5 := (decodeReplayLeaf 16 4124886395793305384558391177434638521528840828491206598946594922012672478678933338455122170486958102955941100443659319310715689602319190272452465818956161333671994972996086954730483185371086552535964347631183744530000468386858059443775600173613568 (-475090870851121263/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_38_1 : ReplayLeaf 20 5 := (decodeReplayLeaf 16 3755995167330309916488381169676037354341236366932809573874759878913869312622374089306445772964250656891423153274714979496505974223829515748942332850095846710032664401530642623290464107879416051480405073916694725999096060777568883763453472767709312 (-432603197589758451/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_38_2 : ReplayLeaf 20 5 := (decodeReplayLeaf 16 3925155765008725073649296879834401473099849851691874972389050035177528743875557821054133916385904367303862684355453120392535482715252819580935802273278952836140320254686987762084678729423185120696147099463572930668024232366478491847438701434945670 (-56510819487509439/12500000000000000:ℚ) true)
private def leaf_adv350B1Span8_38_3 : ReplayLeaf 20 5 := (decodeReplayLeaf 16 3937316738659209275074362888889874918866908384988796164876915428566536334896668694256782660059462092430273685187672421962187709794916930419185341683597605416143707015073530135200170765664030284828069243983306378265614926610424522580401219790086272 (-45348721484270097/10000000000000000:ℚ) true)
private def leaf_adv350B1Span8_38_4 : ReplayLeaf 20 5 := (decodeReplayLeaf 16 4084268915189496151134078163052995727571465047269663329925942430252438673462407256551054198940321588952768893011832773113045813909731827680428705580668854991395927785862479330305842413708842445382979592204288732081818478797903096410742072534360194 (-235206343301476563/50000000000000000:ℚ) true)

private def tree_adv350B1Span8_38 : ChartTree 20 5 :=
  .split 1 false
    (.split 2 false
      (.split 1 true
        (.split 2 true
          (.leaf leaf_adv350B1Span8_38_0)
          (.leaf leaf_adv350B1Span8_38_1))
        (.leaf leaf_adv350B1Span8_38_2))
      (.leaf leaf_adv350B1Span8_38_3))
    (.leaf leaf_adv350B1Span8_38_4)

private theorem support_adv350B1Span8_38 : ∀ j, ((model_adv350B1Span8_38.support j).witness).Valid supportGridAdverse375BLowerB1Span8N64 (18/13:ℚ) := by
  decide +kernel

private theorem leaf_adv350B1Span8_38_0_valid : leaf_adv350B1Span8_38_0.Valid model_adv350B1Span8_38 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_38) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false) leaf_adv350B1Span8_38_0 (by decide +kernel)
private theorem leaf_adv350B1Span8_38_1_valid : leaf_adv350B1Span8_38_1.Valid model_adv350B1Span8_38 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_38) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_adv350B1Span8_38_1 (by decide +kernel)
private theorem leaf_adv350B1Span8_38_2_valid : leaf_adv350B1Span8_38_2.Valid model_adv350B1Span8_38 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_38) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_adv350B1Span8_38_2 (by decide +kernel)
private theorem leaf_adv350B1Span8_38_3_valid : leaf_adv350B1Span8_38_3.Valid model_adv350B1Span8_38 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_38) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true) leaf_adv350B1Span8_38_3 (by decide +kernel)
private theorem leaf_adv350B1Span8_38_4_valid : leaf_adv350B1Span8_38_4.Valid model_adv350B1Span8_38 ((tailRatioRanges (1:ℚ)).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_38) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false true) leaf_adv350B1Span8_38_4 (by decide +kernel)

private theorem valid_adv350B1Span8_38 : tree_adv350B1Span8_38.Valid model_adv350B1Span8_38 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350B1Span8_38_0_valid,leaf_adv350B1Span8_38_1_valid⟩,leaf_adv350B1Span8_38_2_valid⟩,leaf_adv350B1Span8_38_3_valid⟩,leaf_adv350B1Span8_38_4_valid⟩

theorem middlePrimal_replay_adv350B1Span8_38 (p : ℝ) (hpa : (71/20 : ℝ)≤p) (hpb : p≤(18/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B1Span8_38.orders model_adv350B1Span8_38.signs := by
    simpa only [model_adv350B1Span8_38,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B1Span8_38.orders model_adv350B1Span8_38.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B1Span8_38.orders model_adv350B1Span8_38.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B1Span8_38.caps j).Valid (71/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B1Span8_38_0_valid
    · exact cap_adv350B1Span8_38_1_valid
    · exact cap_adv350B1Span8_38_2_valid
    · exact cap_adv350B1Span8_38_3_valid
    · exact cap_adv350B1Span8_38_4_valid
  have hExtra : model_adv350B1Span8_38.extra.eval (chartPoint p X)≤model_adv350B1Span8_38.extra.bound := by
    simp only [model_adv350B1Span8_38,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B1Span8_38.signs i (model_adv350B1Span8_38.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B1Span8_38 p (71/20 : ℝ) (18/5:ℚ) (18/13:ℚ) supportGridAdverse375BLowerB1Span8N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB1Span8N64,support_adv350B1Span8_38,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B1Span8_38 valid_adv350B1Span8_38
private def cap_adv350B1Span8_39_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4155375536371/5000000000000:ℚ),(19227153/50000000:ℚ),(4412459/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_39_2_valid : cap_adv350B1Span8_39_2.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_39_2) (p:=(71/20:ℚ)) (caps:=![⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_39_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(400000000543/400000000000:ℚ),(21561817/100000000:ℚ),(4669327/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_39_3_valid : cap_adv350B1Span8_39_3.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_39_3) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_39_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(166215021421/200000000000:ℚ),(4133411/20000000:ℚ),(19227153/50000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_39_5_valid : cap_adv350B1Span8_39_5.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_39_5) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_39_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3380962111371/5000000000000:ℚ),(36921651/100000000:ℚ),(36921651/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_39_7_valid : cap_adv350B1Span8_39_7.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_39_7) (p:=(71/20:ℚ)) (caps:=![⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B1Span8_39 : ChartReplay 64 54 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB1Span8N64 (by decide) (18/13:ℚ) 499158992155614180685692667651425442029149177886105177016081337715944794935630600910513725196037064229455508793243466839164714675630720004344272161514075819476797170760505455847822826385259008414129294498849478495059887150127005599780997638016487602734607289530996015920001739749918969888547805217122886256702995077285024046686707381257215918180472516161132707963572262448948561986010996221605565031448928549476035546731904608720479113307777776373127991861561080339420778176948526473220783603601066405234130057740550046344188164421922531008666201060815561547031341328979881077393055541964960365908634635097067829554513957592198485483578608623542124351806859658856794044732068276782857949690573291693583250761088490603363120493403882268337808265851791779483881522563564435057929169096533252075326939023935081344998971512189676300070348862108338148449343690715851839883461516464778983694351015147328349593252678668872399299352767889564548718369257029563757740152670779784136963975458858588127038335365624539764902941264981732949503214438548286322949827801078403727862399204669392534195009455426398873141614214418573504236359629091048365351982052550675809124466023888329356649644092702466569245292225649643079391266920952102838597480499004099859200527567256629817784919285113453275731838116433800166072128644850184653999604650645244324806872028143761202528321627031110970968733803664866016163796024416 j.val
  caps := ![cap_adv350B1Span8_38_3,cap_adv350B1Span8_38_0,cap_adv350B1Span8_39_2,cap_adv350B1Span8_39_3,cap_adv350B1Span8_38_2,cap_adv350B1Span8_39_5,cap_adv350B1Span8_38_4,cap_adv350B1Span8_39_7]
  extra := asRow 0 0

private def leaf_adv350B1Span8_39_0 : ReplayLeaf 54 8 := (decodeReplayLeaf 16 4123019299658235872745955943390053835919080179580677036574362091477805469566465491650868589369858285203142085888683050768866956087810111912010234143037198910646254161134730164844929279074168042441570793371933391404315656140343124445106898057920768 (-11871895756934829/2500000000000000:ℚ) true)
private def leaf_adv350B1Span8_39_1 : ReplayLeaf 54 8 := (decodeReplayLeaf 16 3962314812204899271175585677930088652784848013475075210554871235751066509138695393120651135653073616948901030767358592432903562911405393552623517793799834481136358776291755258404442583301843368013217096959022795914763964673266561357695946508566784 (-456366413018854893/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_39_2 : ReplayLeaf 54 8 := (decodeReplayLeaf 16 3997613900125201813782820720485960032544013442587727937344994360933115835793953740936204231271569525888457675997124242838370129533465409012255762839737346050310617839413903425606485059442673181734998551526408044557188939482531301171048247407509760 (-460432049844285093/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_39_3 : ReplayLeaf 54 8 := (decodeReplayLeaf 16 4074879621553923141901374228845410874419860335004380647791568970838956154818654596831765819899646087935351494642426318650045594112246426675802595630128685360955939331887618693019401597890754996476214443378119693893229400075531343092784845335658752 (-93866252274605517/20000000000000000:ℚ) true)
private def leaf_adv350B1Span8_39_4 : ReplayLeaf 54 8 := (decodeReplayLeaf 16 4100894541253696577788214088804049734341488266961229032984643710338806760302540573216539034764630861081650898929888482405907479204023491942787587660246476817694520086936753427635439081341994726476712271057411576049966071424658115864469449379774726 (-94465515965561661/20000000000000000:ℚ) true)
private def leaf_adv350B1Span8_39_5 : ReplayLeaf 54 8 := (decodeReplayLeaf 16 4120584510653773813520429893911408227269081893392152314106092541248577807216603908403443988818615415847424676780039864082249733502814150002974818201355106477086824284457966234501237680197277805108325668905427800166580864373438757479947524853973131 (-148311065230569141633/31250000000000000000:ℚ) true)
private def leaf_adv350B1Span8_39_6 : ReplayLeaf 54 8 := (decodeReplayLeaf 16 4094474649889127357131078008036960150268751955380924795075840429099041723073076679654308695531751720431898223640814142417762250061449723740762435822729992240985905184919953780545320182670421251031598871124694253548614524697573655894848786460147969 (-58948518747882661311/12500000000000000000:ℚ) true)
private def leaf_adv350B1Span8_39_7 : ReplayLeaf 54 8 := (decodeReplayLeaf 16 3420009496122458032833248183018551058878764439726017013470755007570554161649987009734565302878951320876307854501576785739764718425026934230800824873566817263272579048062691906964588285954817405160102229618024495760725654501848682082959573674184834 (-289479596279966658741/62500000000000000000:ℚ) true)
private def leaf_adv350B1Span8_39_8 : ReplayLeaf 54 8 := (decodeReplayLeaf 16 3332115220157040603123830601791057122506629089944849548572250388798104288784572024729836632973484624679235098742697787156393196893883978907046848614804735658067032250056832998535219539540107975361667168585268514430067600022498358718090487072104576 (-1158145701245948506383/250000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_39_9 : ReplayLeaf 54 8 := (decodeReplayLeaf 16 2375272834905187413604757452657010469555077955501845513710108052754290996913175476900142649799634944753081909624943226681165638134752953874095122254832580520424787062367440441658957443335177157566528904861391687316645788466997719160362979054158087 (-11719389094709344743/2500000000000000000:ℚ) true)

private def tree_adv350B1Span8_39 : ChartTree 54 8 :=
  .split 2 false
    (.split 0 false
      (.split 1 true
        (.split 2 true
          (.split 1 false
            (.leaf leaf_adv350B1Span8_39_0)
            (.leaf leaf_adv350B1Span8_39_1))
          (.leaf leaf_adv350B1Span8_39_2))
        (.leaf leaf_adv350B1Span8_39_3))
      (.leaf leaf_adv350B1Span8_39_4))
    (.split 2 true
      (.leaf leaf_adv350B1Span8_39_5)
      (.split 0 false
        (.split 0 true
          (.leaf leaf_adv350B1Span8_39_6)
          (.leaf leaf_adv350B1Span8_39_7))
        (.split 0 true
          (.leaf leaf_adv350B1Span8_39_8)
          (.leaf leaf_adv350B1Span8_39_9))))

private theorem support_adv350B1Span8_39 : ∀ j, ((model_adv350B1Span8_39.support j).witness).Valid supportGridAdverse375BLowerB1Span8N64 (18/13:ℚ) := by
  decide +kernel

private theorem leaf_adv350B1Span8_39_0_valid : leaf_adv350B1Span8_39_0.Valid model_adv350B1Span8_39 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_39) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false) leaf_adv350B1Span8_39_0 (by decide +kernel)
private theorem leaf_adv350B1Span8_39_1_valid : leaf_adv350B1Span8_39_1.Valid model_adv350B1Span8_39 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_39) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_adv350B1Span8_39_1 (by decide +kernel)
private theorem leaf_adv350B1Span8_39_2_valid : leaf_adv350B1Span8_39_2.Valid model_adv350B1Span8_39 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_39) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true true) leaf_adv350B1Span8_39_2 (by decide +kernel)
private theorem leaf_adv350B1Span8_39_3_valid : leaf_adv350B1Span8_39_3.Valid model_adv350B1Span8_39 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_39) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true true) leaf_adv350B1Span8_39_3 (by decide +kernel)
private theorem leaf_adv350B1Span8_39_4_valid : leaf_adv350B1Span8_39_4.Valid model_adv350B1Span8_39 (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_39) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true) leaf_adv350B1Span8_39_4 (by decide +kernel)
private theorem leaf_adv350B1Span8_39_5_valid : leaf_adv350B1Span8_39_5.Valid model_adv350B1Span8_39 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_39) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false) leaf_adv350B1Span8_39_5 (by decide +kernel)
private theorem leaf_adv350B1Span8_39_6_valid : leaf_adv350B1Span8_39_6.Valid model_adv350B1Span8_39 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_39) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 0 false false).bisect 0 true false) leaf_adv350B1Span8_39_6 (by decide +kernel)
private theorem leaf_adv350B1Span8_39_7_valid : leaf_adv350B1Span8_39_7.Valid model_adv350B1Span8_39 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_39) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 0 false false).bisect 0 true true) leaf_adv350B1Span8_39_7 (by decide +kernel)
private theorem leaf_adv350B1Span8_39_8_valid : leaf_adv350B1Span8_39_8.Valid model_adv350B1Span8_39 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_39) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 0 false true).bisect 0 true false) leaf_adv350B1Span8_39_8 (by decide +kernel)
private theorem leaf_adv350B1Span8_39_9_valid : leaf_adv350B1Span8_39_9.Valid model_adv350B1Span8_39 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_39) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 0 false true).bisect 0 true true) leaf_adv350B1Span8_39_9 (by decide +kernel)

private theorem valid_adv350B1Span8_39 : tree_adv350B1Span8_39.Valid model_adv350B1Span8_39 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_adv350B1Span8_39_0_valid,leaf_adv350B1Span8_39_1_valid⟩,leaf_adv350B1Span8_39_2_valid⟩,leaf_adv350B1Span8_39_3_valid⟩,leaf_adv350B1Span8_39_4_valid⟩,⟨leaf_adv350B1Span8_39_5_valid,⟨⟨leaf_adv350B1Span8_39_6_valid,leaf_adv350B1Span8_39_7_valid⟩,⟨leaf_adv350B1Span8_39_8_valid,leaf_adv350B1Span8_39_9_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350B1Span8_39 (p : ℝ) (hpa : (71/20 : ℝ)≤p) (hpb : p≤(18/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B1Span8_39.orders model_adv350B1Span8_39.signs := by
    simpa only [model_adv350B1Span8_39,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B1Span8_39.orders model_adv350B1Span8_39.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B1Span8_39.orders model_adv350B1Span8_39.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B1Span8_39.caps j).Valid (71/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B1Span8_38_3_valid
    · exact cap_adv350B1Span8_38_0_valid
    · exact cap_adv350B1Span8_39_2_valid
    · exact cap_adv350B1Span8_39_3_valid
    · exact cap_adv350B1Span8_38_2_valid
    · exact cap_adv350B1Span8_39_5_valid
    · exact cap_adv350B1Span8_38_4_valid
    · exact cap_adv350B1Span8_39_7_valid
  have hExtra : model_adv350B1Span8_39.extra.eval (chartPoint p X)≤model_adv350B1Span8_39.extra.bound := by
    simp only [model_adv350B1Span8_39,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B1Span8_39.signs i (model_adv350B1Span8_39.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B1Span8_39 p (71/20 : ℝ) (18/5:ℚ) (18/13:ℚ) supportGridAdverse375BLowerB1Span8N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB1Span8N64,support_adv350B1Span8_39,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B1Span8_39 valid_adv350B1Span8_39
private def model_adv350B1Span8_40 : ChartReplay 64 20 6 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB1Span8N64 (by decide) (18/13:ℚ) 31252508724895819124980981185312687450395814350051357353509577034575930019840186056492904834935282199067351363451546236726921473187695352907419386036667349996549445298721683989375720653699066394769298189380790801650160695894599425083862545673526861681570564108260624779441726413943730719850545812966765642103875598698563046854440846484152104897881739221111462479156112390830894717841291854414853518380273701151902221408003973328334564303235259020736054139123079405996951170935213337840138640070258648822926295065660376 j.val
  caps := ![cap_adv350B1Span8_38_3,cap_adv350B1Span8_38_0,cap_adv350B1Span8_38_4,cap_adv350B1Span8_39_2,cap_adv350B1Span8_38_1,cap_adv350B1Span8_39_5]
  extra := asRow 0 0

private def leaf_adv350B1Span8_40_0 : ReplayLeaf 20 6 := (decodeReplayLeaf 16 4120772595545257821284344352219747800606014324115371044640456596126194062931669269381609128140017197701160805627568232192147911267434608749301183407676844526914252245081740719382895528728740684452632268523125403318011363106586092610134451626803456 (-474617064728716827/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_40_1 : ReplayLeaf 20 6 := (decodeReplayLeaf 16 3789238970036334822888914375434360991253859565706641932176565857489924098217333080911455396667376005357738184986406697726874237715596118449314068060581924317742251973390403894527383203403599292784339203752208540070221174332561554447595201554702464 (-109108029020283003/25000000000000000:ℚ) true)
private def leaf_adv350B1Span8_40_2 : ReplayLeaf 20 6 := (decodeReplayLeaf 16 4015100168896007869713017289901441541757637469073678793850906052521808952675553194984893477557646912539856373025702581988063448884280403973897166052957316698582885412108682327321636062292957339918258186797854385666016784847003305613889433429901446 (-462446057533095699/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_40_3 : ReplayLeaf 20 6 := (decodeReplayLeaf 16 3902897385846212909910667590922810786259879998296871915089168615411069589509879925419294484024432674312985271969270226810981067167730151266705787742147896296848334175657754528288846080733931365231851377505291554265524991090011555491966354665906310 (-11238072749095377/2500000000000000:ℚ) true)

private def tree_adv350B1Span8_40 : ChartTree 20 6 :=
  .split 1 true
    (.split 1 false
      (.split 0 false
        (.leaf leaf_adv350B1Span8_40_0)
        (.leaf leaf_adv350B1Span8_40_1))
      (.leaf leaf_adv350B1Span8_40_2))
    (.leaf leaf_adv350B1Span8_40_3)

private theorem support_adv350B1Span8_40 : ∀ j, ((model_adv350B1Span8_40.support j).witness).Valid supportGridAdverse375BLowerB1Span8N64 (18/13:ℚ) := by
  decide +kernel

private theorem leaf_adv350B1Span8_40_0_valid : leaf_adv350B1Span8_40_0.Valid model_adv350B1Span8_40 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_40) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 false false) leaf_adv350B1Span8_40_0 (by decide +kernel)
private theorem leaf_adv350B1Span8_40_1_valid : leaf_adv350B1Span8_40_1.Valid model_adv350B1Span8_40 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_40) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 false true) leaf_adv350B1Span8_40_1 (by decide +kernel)
private theorem leaf_adv350B1Span8_40_2_valid : leaf_adv350B1Span8_40_2.Valid model_adv350B1Span8_40 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_40) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_adv350B1Span8_40_2 (by decide +kernel)
private theorem leaf_adv350B1Span8_40_3_valid : leaf_adv350B1Span8_40_3.Valid model_adv350B1Span8_40 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_40) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B1Span8_40_3 (by decide +kernel)

private theorem valid_adv350B1Span8_40 : tree_adv350B1Span8_40.Valid model_adv350B1Span8_40 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv350B1Span8_40_0_valid,leaf_adv350B1Span8_40_1_valid⟩,leaf_adv350B1Span8_40_2_valid⟩,leaf_adv350B1Span8_40_3_valid⟩

theorem middlePrimal_replay_adv350B1Span8_40 (p : ℝ) (hpa : (71/20 : ℝ)≤p) (hpb : p≤(18/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B1Span8_40.orders model_adv350B1Span8_40.signs := by
    simpa only [model_adv350B1Span8_40,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B1Span8_40.orders model_adv350B1Span8_40.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B1Span8_40.orders model_adv350B1Span8_40.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B1Span8_40.caps j).Valid (71/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B1Span8_38_3_valid
    · exact cap_adv350B1Span8_38_0_valid
    · exact cap_adv350B1Span8_38_4_valid
    · exact cap_adv350B1Span8_39_2_valid
    · exact cap_adv350B1Span8_38_1_valid
    · exact cap_adv350B1Span8_39_5_valid
  have hExtra : model_adv350B1Span8_40.extra.eval (chartPoint p X)≤model_adv350B1Span8_40.extra.bound := by
    simp only [model_adv350B1Span8_40,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B1Span8_40.signs i (model_adv350B1Span8_40.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B1Span8_40 p (71/20 : ℝ) (18/5:ℚ) (18/13:ℚ) supportGridAdverse375BLowerB1Span8N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB1Span8N64,support_adv350B1Span8_40,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B1Span8_40 valid_adv350B1Span8_40
private def model_adv350B1Span8_41 : ChartReplay 64 32 7 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB1Span8N64 (by decide) (18/13:ℚ) 1567561095566191278123131420164979215973175913156855091187568213465788502584703519422840438455574525021478475095238581857818361895563160727039975544309466311355393858015588131997635021512522909026998875112565077849119512446615186058089315581059949454854814627528870928371074735199330208644600489099722411753028215980377679074053671738813183992976855707105446742287078494044517997464085921544914767444310902601989561833960339788326349406027618956797218666489920113764393122672848398613330809779647581116755888394840548172501727627015858245616630170691492004601082222952723962941975850609049799654170756207963268157759041365076452663855322209079873415331844715453673437076127171574875757636367467586115319009435196581739089633934679887894946120715008198964597141027117521094469876580168503464804923566943071846932218099502421263893 j.val
  caps := ![cap_adv350B1Span8_38_0,cap_adv350B1Span8_38_2,cap_adv350B1Span8_38_3,cap_adv350B1Span8_39_2,cap_adv350B1Span8_38_4,cap_adv350B1Span8_39_5,cap_adv350B1Span8_38_1]
  extra := asRow 0 0

private def leaf_adv350B1Span8_41_0 : ReplayLeaf 32 7 := (decodeReplayLeaf 16 4126435146333066845978494952792615914383293178773840075788899485424412382104165446032531007454304398948426004287139796517218407750222712147867961096010716814415978147748782195402092193689728131530888658661073282278181410560413055825518497450000640 (-95053850899185291/20000000000000000:ℚ) true)
private def leaf_adv350B1Span8_41_1 : ReplayLeaf 32 7 := (decodeReplayLeaf 16 3801317635383662378550377041413120073714278257277074185701407756984650840255293781161143167251612506416301353465965547186432800825398954002105935609547587679072933747135563413194287179717602188577100261236608515337394539251036721741778147120636034 (-87564657108184167531/20000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_41_2 : ReplayLeaf 32 7 := (decodeReplayLeaf 16 4003715576129120738768553811187794129287029789135442543244980951675193612245399701802892865603806533152220559022066235124076750487738250526776407563754789098483351514317431764849465357401522655162806619141950065474803134664205004205381429849932034 (-18013078829690574723/3906250000000000000:ℚ) true)
private def leaf_adv350B1Span8_41_3 : ReplayLeaf 32 7 := (decodeReplayLeaf 16 3946609450273231206749615357506480601709500059032593672918674188276391830217680865451498868655134611354659674283714441199350723101439977546895381440938405013706300898514793834044288107723604943554986154711783219862376006857334424155525482448986240 (-45455753460220367283/10000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_41_4 : ReplayLeaf 32 7 := (decodeReplayLeaf 16 3904697775790022353402613500653893443540493975374591593181071950900315950969823143383081260856509779846555543611948909024855420133243465497427619098278868041585963408261780762547035166030819987048937584493198011868164684413326708461696540995043462 (-449730275173219767/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_41_5 : ReplayLeaf 32 7 := (decodeReplayLeaf 16 3948572920054401029945208670749966594728515310090157896215316753566424791014988818700740326449263151486808439682478488616122333498949633169532808532674545340519675566088059981472229857722141838212137436459053410616261835096597433268817394510553350 (-568479586599760923183/125000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_41_6 : ReplayLeaf 32 7 := (decodeReplayLeaf 16 4073291696429367691696223492648599623572962557163630870463704568085638383061379752761055303386192200503089123101385761880344795284999826950942570629921828841566896388952310742466504298216568146779916101620314950320676717232704989609024377398112386 (-23457418690997811/5000000000000000:ℚ) true)

private def tree_adv350B1Span8_41 : ChartTree 32 7 :=
  .split 2 false
    (.split 2 true
      (.split 1 true
        (.split 0 false
          (.split 1 false
            (.split 0 true
              (.leaf leaf_adv350B1Span8_41_0)
              (.leaf leaf_adv350B1Span8_41_1))
            (.leaf leaf_adv350B1Span8_41_2))
          (.leaf leaf_adv350B1Span8_41_3))
        (.leaf leaf_adv350B1Span8_41_4))
      (.leaf leaf_adv350B1Span8_41_5))
    (.leaf leaf_adv350B1Span8_41_6)

private theorem support_adv350B1Span8_41 : ∀ j, ((model_adv350B1Span8_41.support j).witness).Valid supportGridAdverse375BLowerB1Span8N64 (18/13:ℚ) := by
  decide +kernel

private theorem leaf_adv350B1Span8_41_0_valid : leaf_adv350B1Span8_41_0.Valid model_adv350B1Span8_41 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_41) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false) leaf_adv350B1Span8_41_0 (by decide +kernel)
private theorem leaf_adv350B1Span8_41_1_valid : leaf_adv350B1Span8_41_1.Valid model_adv350B1Span8_41 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_41) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true true) leaf_adv350B1Span8_41_1 (by decide +kernel)
private theorem leaf_adv350B1Span8_41_2_valid : leaf_adv350B1Span8_41_2.Valid model_adv350B1Span8_41 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_41) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_adv350B1Span8_41_2 (by decide +kernel)
private theorem leaf_adv350B1Span8_41_3_valid : leaf_adv350B1Span8_41_3.Valid model_adv350B1Span8_41 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_41) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true) leaf_adv350B1Span8_41_3 (by decide +kernel)
private theorem leaf_adv350B1Span8_41_4_valid : leaf_adv350B1Span8_41_4.Valid model_adv350B1Span8_41 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_41) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 1 true true) leaf_adv350B1Span8_41_4 (by decide +kernel)
private theorem leaf_adv350B1Span8_41_5_valid : leaf_adv350B1Span8_41_5.Valid model_adv350B1Span8_41 (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_41) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true true) leaf_adv350B1Span8_41_5 (by decide +kernel)
private theorem leaf_adv350B1Span8_41_6_valid : leaf_adv350B1Span8_41_6.Valid model_adv350B1Span8_41 ((tailRatioRanges (1:ℚ)).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_41) (R:=(tailRatioRanges (1:ℚ)).bisect 2 false true) leaf_adv350B1Span8_41_6 (by decide +kernel)

private theorem valid_adv350B1Span8_41 : tree_adv350B1Span8_41.Valid model_adv350B1Span8_41 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_adv350B1Span8_41_0_valid,leaf_adv350B1Span8_41_1_valid⟩,leaf_adv350B1Span8_41_2_valid⟩,leaf_adv350B1Span8_41_3_valid⟩,leaf_adv350B1Span8_41_4_valid⟩,leaf_adv350B1Span8_41_5_valid⟩,leaf_adv350B1Span8_41_6_valid⟩

theorem middlePrimal_replay_adv350B1Span8_41 (p : ℝ) (hpa : (71/20 : ℝ)≤p) (hpb : p≤(18/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B1Span8_41.orders model_adv350B1Span8_41.signs := by
    simpa only [model_adv350B1Span8_41,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B1Span8_41.orders model_adv350B1Span8_41.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B1Span8_41.orders model_adv350B1Span8_41.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B1Span8_41.caps j).Valid (71/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B1Span8_38_0_valid
    · exact cap_adv350B1Span8_38_2_valid
    · exact cap_adv350B1Span8_38_3_valid
    · exact cap_adv350B1Span8_39_2_valid
    · exact cap_adv350B1Span8_38_4_valid
    · exact cap_adv350B1Span8_39_5_valid
    · exact cap_adv350B1Span8_38_1_valid
  have hExtra : model_adv350B1Span8_41.extra.eval (chartPoint p X)≤model_adv350B1Span8_41.extra.bound := by
    simp only [model_adv350B1Span8_41,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B1Span8_41.signs i (model_adv350B1Span8_41.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B1Span8_41 p (71/20 : ℝ) (18/5:ℚ) (18/13:ℚ) supportGridAdverse375BLowerB1Span8N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB1Span8N64,support_adv350B1Span8_41,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B1Span8_41 valid_adv350B1Span8_41
private def model_adv350B1Span8_42 : ChartReplay 64 27 5 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB1Span8N64 (by decide) (18/13:ℚ) 571847072392231334766365954831802524545982525775233102203238883279405365834337479490217289617452578851916587273705143263220362853828222243826023273820434565077641588437764203965076799456394981948502933603905951318696542450826205791833718924906656838516433868495245403050444758787173964334771544746063397585642956243600222071287668140279577189561718790124616108975251430634564342494970509140750573505604372030233384660349278810025901584958318781960030690875918438054182161993437790577307946840511928378540908548748777430620630373169344709484145592471816798952630733007708862031281158855501208632090599056582303981423708166188163376403279514328069916091548102768890282122116809705387335792451381103523 j.val
  caps := ![cap_adv350B1Span8_39_3,cap_adv350B1Span8_38_0,cap_adv350B1Span8_39_5,cap_adv350B1Span8_39_2,cap_adv350B1Span8_38_1]
  extra := asRow 0 0

private def leaf_adv350B1Span8_42_0 : ReplayLeaf 27 5 := (decodeReplayLeaf 16 4121750866193969425319998556164805710789674325263582072077137409260501997644066517369995314544118272244817596339327417044111543421662349010205436123358215801214346506451655335256746228215985736415757268502992525886725867285455175506080291084140800 (-47472973524452079/10000000000000000:ℚ) true)
private def leaf_adv350B1Span8_42_1 : ReplayLeaf 27 5 := (decodeReplayLeaf 16 3766173604845855521297234935127866298048484526368878774250039348236264474083956595493397867500661109771228817695927192671676105572336583878850395902062053846849773242300391055414691054500815851982679793891523248898755065931822606107444259657805954 (-43377551763233133/10000000000000000:ℚ) true)
private def leaf_adv350B1Span8_42_2 : ReplayLeaf 27 5 := (decodeReplayLeaf 16 3945950775472533382910682772278969289045268722768196781566447517334027774152404871356237142328632241187435121140328119809498971726334560387605017457399228131818021009549918279058893617837370891553003930623095360918366115150047562432579771984474244 (-454481656179351621/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_42_3 : ReplayLeaf 27 5 := (decodeReplayLeaf 16 3999860552144318242300971235519224687455711665894222516864566343666241859660856400463382557356492129697662925202694962008668670584607878279405722103798874884136790853746676144838269407753967725988119357838212104265040855169995966809934916361699588 (-287931757880629665021/62500000000000000000:ℚ) true)
private def leaf_adv350B1Span8_42_4 : ReplayLeaf 27 5 := (decodeReplayLeaf 16 3824942957504914930224537721113229132260462157416008403405198475148627962589589976777250663502322559093096578185629106574111491752518256914493976309564850010553314987792011732588712814593050660245664108104019158745583031535013474249000414278226054 (-11013609439808217/2500000000000000:ℚ) true)
private def leaf_adv350B1Span8_42_5 : ReplayLeaf 27 5 := (decodeReplayLeaf 16 3858914589614447455111193732561561907681448296823522792498646683268583521730141979013338681790178978674129578937699817668031319500724674244623045361743730576833666105486188976361205622072631729376496232698126585178209943053189024176070198177177730 (-444457120087580841/100000000000000000:ℚ) true)

private def tree_adv350B1Span8_42 : ChartTree 27 5 :=
  .split 2 true
    (.split 1 true
      (.split 2 false
        (.split 1 false
          (.split 0 true
            (.leaf leaf_adv350B1Span8_42_0)
            (.leaf leaf_adv350B1Span8_42_1))
          (.leaf leaf_adv350B1Span8_42_2))
        (.leaf leaf_adv350B1Span8_42_3))
      (.leaf leaf_adv350B1Span8_42_4))
    (.leaf leaf_adv350B1Span8_42_5)

private theorem support_adv350B1Span8_42 : ∀ j, ((model_adv350B1Span8_42.support j).witness).Valid supportGridAdverse375BLowerB1Span8N64 (18/13:ℚ) := by
  decide +kernel

private theorem leaf_adv350B1Span8_42_0_valid : leaf_adv350B1Span8_42_0.Valid model_adv350B1Span8_42 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_42) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false) leaf_adv350B1Span8_42_0 (by decide +kernel)
private theorem leaf_adv350B1Span8_42_1_valid : leaf_adv350B1Span8_42_1.Valid model_adv350B1Span8_42 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_42) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true) leaf_adv350B1Span8_42_1 (by decide +kernel)
private theorem leaf_adv350B1Span8_42_2_valid : leaf_adv350B1Span8_42_2.Valid model_adv350B1Span8_42 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_42) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv350B1Span8_42_2 (by decide +kernel)
private theorem leaf_adv350B1Span8_42_3_valid : leaf_adv350B1Span8_42_3.Valid model_adv350B1Span8_42 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_42) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_adv350B1Span8_42_3 (by decide +kernel)
private theorem leaf_adv350B1Span8_42_4_valid : leaf_adv350B1Span8_42_4.Valid model_adv350B1Span8_42 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_42) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) leaf_adv350B1Span8_42_4 (by decide +kernel)
private theorem leaf_adv350B1Span8_42_5_valid : leaf_adv350B1Span8_42_5.Valid model_adv350B1Span8_42 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_42) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv350B1Span8_42_5 (by decide +kernel)

private theorem valid_adv350B1Span8_42 : tree_adv350B1Span8_42.Valid model_adv350B1Span8_42 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_adv350B1Span8_42_0_valid,leaf_adv350B1Span8_42_1_valid⟩,leaf_adv350B1Span8_42_2_valid⟩,leaf_adv350B1Span8_42_3_valid⟩,leaf_adv350B1Span8_42_4_valid⟩,leaf_adv350B1Span8_42_5_valid⟩

theorem middlePrimal_replay_adv350B1Span8_42 (p : ℝ) (hpa : (71/20 : ℝ)≤p) (hpb : p≤(18/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B1Span8_42.orders model_adv350B1Span8_42.signs := by
    simpa only [model_adv350B1Span8_42,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B1Span8_42.orders model_adv350B1Span8_42.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B1Span8_42.orders model_adv350B1Span8_42.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B1Span8_42.caps j).Valid (71/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B1Span8_39_3_valid
    · exact cap_adv350B1Span8_38_0_valid
    · exact cap_adv350B1Span8_39_5_valid
    · exact cap_adv350B1Span8_39_2_valid
    · exact cap_adv350B1Span8_38_1_valid
  have hExtra : model_adv350B1Span8_42.extra.eval (chartPoint p X)≤model_adv350B1Span8_42.extra.bound := by
    simp only [model_adv350B1Span8_42,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B1Span8_42.signs i (model_adv350B1Span8_42.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B1Span8_42 p (71/20 : ℝ) (18/5:ℚ) (18/13:ℚ) supportGridAdverse375BLowerB1Span8N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB1Span8N64,support_adv350B1Span8_42,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B1Span8_42 valid_adv350B1Span8_42
private def model_adv350B1Span8_43 : ChartReplay 64 24 5 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB1Span8N64 (by decide) (18/13:ℚ) 521622408816601892464447124859196501445301105422871702385909198832295876132711257324128103786532804195834822197316976893157310645008994719551993191811135824836189431727393587552928478503085135129571025859701663543762946738571300799496288209131950789798276890497850381979743365899909385815883537187469496356013540229796249657988687163139704830204691635978457645680581025301569853078658546658875143994435543779801747226664473014073533800924690128152630541506967077574920646847766781981441711029756637666563141003861754593632387107610635743467391492747059223627193308747875701902782110408985627523405270259210752467060919203 j.val
  caps := ![cap_adv350B1Span8_38_0,cap_adv350B1Span8_38_1,cap_adv350B1Span8_39_2,cap_adv350B1Span8_39_3,cap_adv350B1Span8_39_5]
  extra := asRow 0 0

private def leaf_adv350B1Span8_43_0 : ReplayLeaf 24 5 := (decodeReplayLeaf 16 4122614139640644794393820905881102466313272459901288134248174412645775759198332055046939036627321666448174356461373204732412607718397352941113510594988706854725303439073037557947900332978082504363386619852624605888645412832607525677572795968619008 (-237414585154740291/50000000000000000:ℚ) true)
private def leaf_adv350B1Span8_43_1 : ReplayLeaf 24 5 := (decodeReplayLeaf 16 3863796435728051104168130448998240794971362808995637306235986335447790381919200654929091539473963998027532191305554801716013049312158170596981554125540263782044715170089331817402340990891399246645755442881845907236881094399484632338129735777595522 (-44501939445914493/10000000000000000:ℚ) true)
private def leaf_adv350B1Span8_43_2 : ReplayLeaf 24 5 := (decodeReplayLeaf 16 4013693504366915043266517009504467615959534246356411740796257973927449118215136507502205212073632610822684858636126574818313249008851050737218823055861699578375029397606668253245126337500528374598922898863995976818803557910365611872586380038180994 (-462284045085581973/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_43_3 : ReplayLeaf 24 5 := (decodeReplayLeaf 16 4000368701728580168495963368413988426962647784663602833238243340159623447649373425909086031967921106475208541815082458055636541903658932567402054777751487217514512438591627989657039884783653152871016438789896879207826256736343800610294452265009280 (-23037467074275837/5000000000000000:ℚ) true)
private def leaf_adv350B1Span8_43_4 : ReplayLeaf 24 5 := (decodeReplayLeaf 16 4015113973769638830858325016629936994115699725828266279059950674116420652227315797660801525412450710083301303892121393296718712930657128270328201445137164229736532323753259491223737752355993956868777917127094217587801065168846457308088162633351296 (-23122382306299197/5000000000000000:ℚ) true)

private def tree_adv350B1Span8_43 : ChartTree 24 5 :=
  .split 1 true
    (.split 2 true
      (.split 1 false
        (.split 2 false
          (.leaf leaf_adv350B1Span8_43_0)
          (.leaf leaf_adv350B1Span8_43_1))
        (.leaf leaf_adv350B1Span8_43_2))
      (.leaf leaf_adv350B1Span8_43_3))
    (.leaf leaf_adv350B1Span8_43_4)

private theorem support_adv350B1Span8_43 : ∀ j, ((model_adv350B1Span8_43.support j).witness).Valid supportGridAdverse375BLowerB1Span8N64 (18/13:ℚ) := by
  decide +kernel

private theorem leaf_adv350B1Span8_43_0_valid : leaf_adv350B1Span8_43_0.Valid model_adv350B1Span8_43 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_43) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false) leaf_adv350B1Span8_43_0 (by decide +kernel)
private theorem leaf_adv350B1Span8_43_1_valid : leaf_adv350B1Span8_43_1.Valid model_adv350B1Span8_43 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_43) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_adv350B1Span8_43_1 (by decide +kernel)
private theorem leaf_adv350B1Span8_43_2_valid : leaf_adv350B1Span8_43_2.Valid model_adv350B1Span8_43 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_43) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_adv350B1Span8_43_2 (by decide +kernel)
private theorem leaf_adv350B1Span8_43_3_valid : leaf_adv350B1Span8_43_3.Valid model_adv350B1Span8_43 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_43) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) leaf_adv350B1Span8_43_3 (by decide +kernel)
private theorem leaf_adv350B1Span8_43_4_valid : leaf_adv350B1Span8_43_4.Valid model_adv350B1Span8_43 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_43) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B1Span8_43_4 (by decide +kernel)

private theorem valid_adv350B1Span8_43 : tree_adv350B1Span8_43.Valid model_adv350B1Span8_43 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350B1Span8_43_0_valid,leaf_adv350B1Span8_43_1_valid⟩,leaf_adv350B1Span8_43_2_valid⟩,leaf_adv350B1Span8_43_3_valid⟩,leaf_adv350B1Span8_43_4_valid⟩

theorem middlePrimal_replay_adv350B1Span8_43 (p : ℝ) (hpa : (71/20 : ℝ)≤p) (hpb : p≤(18/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B1Span8_43.orders model_adv350B1Span8_43.signs := by
    simpa only [model_adv350B1Span8_43,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B1Span8_43.orders model_adv350B1Span8_43.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B1Span8_43.orders model_adv350B1Span8_43.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B1Span8_43.caps j).Valid (71/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B1Span8_38_0_valid
    · exact cap_adv350B1Span8_38_1_valid
    · exact cap_adv350B1Span8_39_2_valid
    · exact cap_adv350B1Span8_39_3_valid
    · exact cap_adv350B1Span8_39_5_valid
  have hExtra : model_adv350B1Span8_43.extra.eval (chartPoint p X)≤model_adv350B1Span8_43.extra.bound := by
    simp only [model_adv350B1Span8_43,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B1Span8_43.signs i (model_adv350B1Span8_43.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B1Span8_43 p (71/20 : ℝ) (18/5:ℚ) (18/13:ℚ) supportGridAdverse375BLowerB1Span8N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB1Span8N64,support_adv350B1Span8_43,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B1Span8_43 valid_adv350B1Span8_43
private def model_adv350B1Span8_44 : ChartReplay 64 18 4 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB1Span8N64 (by decide) (18/13:ℚ) 2215993477778094181548145200161434069185700024073130726713332526321126194128666337913092061758689741821824686106917585150551115673298329158521820757142567453738372486268894916893331223033831560711168867444455907546732883860686840463104118263992870145042911562120911738393373855508359810002875644815069113239241459905472392506327055726601922498144076157397797064743005911837105525774892102245174769277835450586079350027487861418205624221456758042318440835599534324832 j.val
  caps := ![cap_adv350B1Span8_38_0,cap_adv350B1Span8_38_1,cap_adv350B1Span8_39_2,cap_adv350B1Span8_39_5]
  extra := asRow 0 0

private def leaf_adv350B1Span8_44_0 : ReplayLeaf 18 4 := (decodeReplayLeaf 16 4126468095701261201239137828288448108868944196658394911949673032909237301504035442407209585500118557895592928089113679865666057363620449189263200447291997439949580623112289920798175782991843452241766985199866149449828013613493550002358283103470080 (-475273052630188803/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_44_1 : ReplayLeaf 18 4 := (decodeReplayLeaf 16 3962796367872224185651665467650283917659662991702193959105932460784097023937983847557193193459034342792112403974321524373997291237260274745779913444129697260961695886790443572648800446676301154661100625057802931805563921539920309136460215574159488 (-456421879740296241/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_44_2 : ReplayLeaf 18 4 := (decodeReplayLeaf 16 3926162010061736407413416005614508269072023201574554644625610558859434773905595283168136769515845493123031623270633695527293441570188252961886535525728244259778953060875613255590044867377513472826077321665583454388027980049834820913804780181217408 (-45220245518589009/10000000000000000:ℚ) true)

private def tree_adv350B1Span8_44 : ChartTree 18 4 :=
  .split 1 true
    (.split 1 false
      (.leaf leaf_adv350B1Span8_44_0)
      (.leaf leaf_adv350B1Span8_44_1))
    (.leaf leaf_adv350B1Span8_44_2)

private theorem support_adv350B1Span8_44 : ∀ j, ((model_adv350B1Span8_44.support j).witness).Valid supportGridAdverse375BLowerB1Span8N64 (18/13:ℚ) := by
  decide +kernel

private theorem leaf_adv350B1Span8_44_0_valid : leaf_adv350B1Span8_44_0.Valid model_adv350B1Span8_44 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_44) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) leaf_adv350B1Span8_44_0 (by decide +kernel)
private theorem leaf_adv350B1Span8_44_1_valid : leaf_adv350B1Span8_44_1.Valid model_adv350B1Span8_44 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_44) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_adv350B1Span8_44_1 (by decide +kernel)
private theorem leaf_adv350B1Span8_44_2_valid : leaf_adv350B1Span8_44_2.Valid model_adv350B1Span8_44 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_44) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B1Span8_44_2 (by decide +kernel)

private theorem valid_adv350B1Span8_44 : tree_adv350B1Span8_44.Valid model_adv350B1Span8_44 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv350B1Span8_44_0_valid,leaf_adv350B1Span8_44_1_valid⟩,leaf_adv350B1Span8_44_2_valid⟩

theorem middlePrimal_replay_adv350B1Span8_44 (p : ℝ) (hpa : (71/20 : ℝ)≤p) (hpb : p≤(18/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B1Span8_44.orders model_adv350B1Span8_44.signs := by
    simpa only [model_adv350B1Span8_44,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B1Span8_44.orders model_adv350B1Span8_44.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B1Span8_44.orders model_adv350B1Span8_44.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B1Span8_44.caps j).Valid (71/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B1Span8_38_0_valid
    · exact cap_adv350B1Span8_38_1_valid
    · exact cap_adv350B1Span8_39_2_valid
    · exact cap_adv350B1Span8_39_5_valid
  have hExtra : model_adv350B1Span8_44.extra.eval (chartPoint p X)≤model_adv350B1Span8_44.extra.bound := by
    simp only [model_adv350B1Span8_44,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B1Span8_44.signs i (model_adv350B1Span8_44.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B1Span8_44 p (71/20 : ℝ) (18/5:ℚ) (18/13:ℚ) supportGridAdverse375BLowerB1Span8N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB1Span8N64,support_adv350B1Span8_44,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B1Span8_44 valid_adv350B1Span8_44
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (71/20 : ℝ)≤p) (hb : p≤(18/5 : ℝ))
    (i : Fin 7) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 7 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]]]
    let S : Fin 7 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![false,false,false]],![![true,true,true],![true,false,false],![true,true,true]],![![true,true,true],![true,false,false],![false,true,true]],![![true,true,true],![true,false,false],![true,false,true]],![![true,true,true],![true,false,false],![false,false,true]],![![true,true,true],![true,false,false],![true,true,false]],![![true,true,true],![true,false,false],![false,true,false]]]
    OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B1Span8_38 p ha hb X h
  · exact middlePrimal_replay_adv350B1Span8_39 p ha hb X h
  · exact middlePrimal_replay_adv350B1Span8_40 p ha hb X h
  · exact middlePrimal_replay_adv350B1Span8_41 p ha hb X h
  · exact middlePrimal_replay_adv350B1Span8_42 p ha hb X h
  · exact middlePrimal_replay_adv350B1Span8_43 p ha hb X h
  · exact middlePrimal_replay_adv350B1Span8_44 p ha hb X h

#print axioms solution
