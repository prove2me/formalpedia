-- Prove2me | solution 1 for Hlawka350.advB1Span8p15
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:10:56.633802+00:00
-- url     : https://prove2.me/submissions/02f27f35-3ad5-4fc0-9327-9ec99212a60c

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
private def cap_adv350B1Span8_26_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(400000000543/400000000000:ℚ),(4669327/100000000:ℚ),(4669327/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_26_0_valid : cap_adv350B1Span8_26_0.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_26_0) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_26_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(400000000543/400000000000:ℚ),(819191/100000000:ℚ),(4669327/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_26_1_valid : cap_adv350B1Span8_26_1.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_26_1) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(2277912577/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/312500000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_26_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(819191/100000000:ℚ),(819191/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_26_2_valid : cap_adv350B1Span8_26_2.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_26_2) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2277912577/312500000000:ℚ)⟩,⟨(2277912577/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/312500000000:ℚ),(2277912577/312500000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_26_3 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9807493171543/10000000000000:ℚ),(1064933/12500000:ℚ),(814943/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_26_3_valid : cap_adv350B1Span8_26_3.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_26_3) (p:=(71/20:ℚ)) (caps:=![⟨(2277912577/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/312500000000:ℚ),(2277912577/312500000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(2277912577/312500000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_26_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4903746592293/5000000000000:ℚ),(4645997/100000000:ℚ),(1064933/12500000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_26_4_valid : cap_adv350B1Span8_26_4.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_26_4) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(2277912577/312500000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(2277912577/312500000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_26_5 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4903746592293/5000000000000:ℚ),(1064933/12500000:ℚ),(4645997/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_26_5_valid : cap_adv350B1Span8_26_5.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_26_5) (p:=(71/20:ℚ)) (caps:=![⟨(2277912577/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/312500000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_26_6 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4155375536371/5000000000000:ℚ),(4412459/100000000:ℚ),(19227153/50000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_26_6_valid : cap_adv350B1Span8_26_6.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_26_6) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_26_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(166215021421/200000000000:ℚ),(19227153/50000000:ℚ),(4133411/20000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_26_7_valid : cap_adv350B1Span8_26_7.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_26_7) (p:=(71/20:ℚ)) (caps:=![⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_26_8 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(21561817/100000000:ℚ),(21561817/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_26_8_valid : cap_adv350B1Span8_26_8.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_26_8) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_26_9 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(400000000543/400000000000:ℚ),(4669327/100000000:ℚ),(21561817/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_26_9_valid : cap_adv350B1Span8_26_9.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_26_9) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_26_10 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4155375536371/5000000000000:ℚ),(19227153/50000000:ℚ),(4412459/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_26_10_valid : cap_adv350B1Span8_26_10.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_26_10) (p:=(71/20:ℚ)) (caps:=![⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_26_11 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(166215021421/200000000000:ℚ),(4133411/20000000:ℚ),(19227153/50000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_26_11_valid : cap_adv350B1Span8_26_11.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_26_11) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B1Span8_26 : ChartReplay 64 47 12 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB1Span8N64 (by decide) (18/13:ℚ) 33090783148268592322850913476981274065081021385965028471648859125040939944041841895139255414644217693828102073566322857379856145251479126993595103201944146693393248469231344731815202933939825892812408570942100384515831093374608201926274649323876213529213372263359507582006435119450081451706976306710228208089835062148946764607837958741215719743808779541105228683362720832246834944394539240296202876138929897342779548595490144834369453678484219507436777099050483502794274986356547518713736047162522844960360733802964959492527100891716945401919122987663117993140556508350799264058274187997044124718076864064288976972486309333770172696954505128108892614269904594157854140841369632715603323727535200646484243886603965939983536526877128073978746797906475356253484394751516654264251167267612840300714306952479736939774443192413162495897261703954921455798963829785980743442529526516098311434881554725396645242518558227727637702937666190278741284948989171297652346587210198093877598290354945643879515745604405769112335366671417880089163017991423884356332521927854529454340473789528830171783521937235300463888278053417466706929424984079611318355212684140508713561049244153967008644347323891277515702847730721741334798273612707 j.val
  caps := ![cap_adv350B1Span8_26_0,cap_adv350B1Span8_26_1,cap_adv350B1Span8_26_2,cap_adv350B1Span8_26_3,cap_adv350B1Span8_26_4,cap_adv350B1Span8_26_5,cap_adv350B1Span8_26_6,cap_adv350B1Span8_26_7,cap_adv350B1Span8_26_8,cap_adv350B1Span8_26_9,cap_adv350B1Span8_26_10,cap_adv350B1Span8_26_11]
  extra := asRow 0 0

private def leaf_adv350B1Span8_26_0 : ReplayLeaf 47 12 := (decodeReplayLeaf 16 4125341461731418425398514130953857346711345525182438164643032656399711245106525142818470142303942655786013305990199582948496753249300835008404045156389738581238083287938180354181713854783630222869661562236979824849802833830975496460216060021309696 (-148482277235072282733/31250000000000000000:ℚ) true)
private def leaf_adv350B1Span8_26_1 : ReplayLeaf 47 12 := (decodeReplayLeaf 16 4103282940673373010222052798073746120202607374683726167966382102636772461160394568032707279311933300339919674280640731937156132799081640271474152293522562479710042064693824488659038603224633365903027134959089068801757353672143103626310156409356418 (-9452053377870597/2000000000000000:ℚ) true)
private def leaf_adv350B1Span8_26_2 : ReplayLeaf 47 12 := (decodeReplayLeaf 16 3972897758564753284554645548845599235464880343240252559308000528042069279773910477047883744661815326818957643973983771680264262893359343072999118809294266803482474508637309169263227460721072645082421430350657491239212640959027226463181157280211074 (-228792660310716657/50000000000000000:ℚ) true)
private def leaf_adv350B1Span8_26_3 : ReplayLeaf 47 12 := (decodeReplayLeaf 16 4095443100844708691747619856999194332680068821204487205148006323239959151418088554039695630513276754974358711511703802904031089896287016687371091215462367607244066008031614204557621720959077127476890730363589526439532350753573364852093183092551810 (-235849845308786643/50000000000000000:ℚ) true)
private def leaf_adv350B1Span8_26_4 : ReplayLeaf 47 12 := (decodeReplayLeaf 16 3817823159047276105311584674182204270084026433652778333605784830710968323898716909314397775772764312346303382382228039372029342402849351764881655398872487691504435519360888330957462316907266469281621079577505700199857141429010053921346014898692226 (-87944868551867679/20000000000000000:ℚ) true)
private def leaf_adv350B1Span8_26_5 : ReplayLeaf 47 12 := (decodeReplayLeaf 16 3914617020291420871876921778786303617271785278093149652810564613415037223456181451410149577713524696164636141126879295612173819204484914140725622393885376287025300512283258204471776583506610295955571087669923325534308182319982280961773332181139584 (-90174548694204519/20000000000000000:ℚ) true)
private def leaf_adv350B1Span8_26_6 : ReplayLeaf 47 12 := (decodeReplayLeaf 16 3878612789844841190561138863077280830545133681523939721319714942610979495385009456824587238400716721145762465437845298138719303681494499408021844821757881616492804939359239277954854975151559626822925601966540179592133517257354367458042720296669318 (-446725896837877833/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_26_7 : ReplayLeaf 47 12 := (decodeReplayLeaf 16 4087612898380654148774820907854015697310659623718165733425050652748139909991673884592326634894923392766570804723867733803283366973475054631543146611146209354447045931800287366556276371597854158245369261850596966430472059981422357902293978519670914 (-58849729718811183/12500000000000000:ℚ) true)
private def leaf_adv350B1Span8_26_8 : ReplayLeaf 47 12 := (decodeReplayLeaf 16 3934213455160920002330523703091472900353257034879737496671909032927438165623551459209674758047253773513406577905771829979615929917447807663541617358946825127079057360224802699282065430980555329683174458501583951397533352687491836823578624502493314 (-70801530819471/15625000000000:ℚ) true)
private def leaf_adv350B1Span8_26_9 : ReplayLeaf 47 12 := (decodeReplayLeaf 16 4121644698901670616370877850075058412571842320629943156197442884397450650929648068809355318968378750134279434591127236596345477585147113356669952669328767870690949242799758601643425667299410766540494140591315361757166211499671497306133384523071618 (-1186793781915890501061/250000000000000000000:ℚ) true)

private def tree_adv350B1Span8_26 : ChartTree 47 12 :=
  .split 1 false
    (.split 2 true
      (.split 2 false
        (.split 1 true
          (.split 0 false
            (.split 0 true
              (.split 1 false
                (.split 2 true
                  (.split 2 false
                    (.leaf leaf_adv350B1Span8_26_0)
                    (.leaf leaf_adv350B1Span8_26_1))
                  (.leaf leaf_adv350B1Span8_26_2))
                (.leaf leaf_adv350B1Span8_26_3))
              (.leaf leaf_adv350B1Span8_26_4))
            (.leaf leaf_adv350B1Span8_26_5))
          (.leaf leaf_adv350B1Span8_26_6))
        (.leaf leaf_adv350B1Span8_26_7))
      (.leaf leaf_adv350B1Span8_26_8))
    (.leaf leaf_adv350B1Span8_26_9)

private theorem support_adv350B1Span8_26 : ∀ j, ((model_adv350B1Span8_26.support j).witness).Valid supportGridAdverse375BLowerB1Span8N64 (18/13:ℚ) := by
  decide +kernel

private theorem leaf_adv350B1Span8_26_0_valid : leaf_adv350B1Span8_26_0.Valid model_adv350B1Span8_26 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_26) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false) leaf_adv350B1Span8_26_0 (by decide +kernel)
private theorem leaf_adv350B1Span8_26_1_valid : leaf_adv350B1Span8_26_1.Valid model_adv350B1Span8_26 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_26) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 2 false true) leaf_adv350B1Span8_26_1 (by decide +kernel)
private theorem leaf_adv350B1Span8_26_2_valid : leaf_adv350B1Span8_26_2.Valid model_adv350B1Span8_26 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_26) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 true true) leaf_adv350B1Span8_26_2 (by decide +kernel)
private theorem leaf_adv350B1Span8_26_3_valid : leaf_adv350B1Span8_26_3.Valid model_adv350B1Span8_26 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_26) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true) leaf_adv350B1Span8_26_3 (by decide +kernel)
private theorem leaf_adv350B1Span8_26_4_valid : leaf_adv350B1Span8_26_4.Valid model_adv350B1Span8_26 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_26) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 0 true true) leaf_adv350B1Span8_26_4 (by decide +kernel)
private theorem leaf_adv350B1Span8_26_5_valid : leaf_adv350B1Span8_26_5.Valid model_adv350B1Span8_26 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_26) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 false true) leaf_adv350B1Span8_26_5 (by decide +kernel)
private theorem leaf_adv350B1Span8_26_6_valid : leaf_adv350B1Span8_26_6.Valid model_adv350B1Span8_26 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_26) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true true) leaf_adv350B1Span8_26_6 (by decide +kernel)
private theorem leaf_adv350B1Span8_26_7_valid : leaf_adv350B1Span8_26_7.Valid model_adv350B1Span8_26 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_26) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false true) leaf_adv350B1Span8_26_7 (by decide +kernel)
private theorem leaf_adv350B1Span8_26_8_valid : leaf_adv350B1Span8_26_8.Valid model_adv350B1Span8_26 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_26) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true) leaf_adv350B1Span8_26_8 (by decide +kernel)
private theorem leaf_adv350B1Span8_26_9_valid : leaf_adv350B1Span8_26_9.Valid model_adv350B1Span8_26 ((tailRatioRanges (1:ℚ)).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_26) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false true) leaf_adv350B1Span8_26_9 (by decide +kernel)

private theorem valid_adv350B1Span8_26 : tree_adv350B1Span8_26.Valid model_adv350B1Span8_26 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv350B1Span8_26_0_valid,leaf_adv350B1Span8_26_1_valid⟩,leaf_adv350B1Span8_26_2_valid⟩,leaf_adv350B1Span8_26_3_valid⟩,leaf_adv350B1Span8_26_4_valid⟩,leaf_adv350B1Span8_26_5_valid⟩,leaf_adv350B1Span8_26_6_valid⟩,leaf_adv350B1Span8_26_7_valid⟩,leaf_adv350B1Span8_26_8_valid⟩,leaf_adv350B1Span8_26_9_valid⟩

theorem middlePrimal_replay_adv350B1Span8_26 (p : ℝ) (hpa : (71/20 : ℝ)≤p) (hpb : p≤(18/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B1Span8_26.orders model_adv350B1Span8_26.signs := by
    simpa only [model_adv350B1Span8_26,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B1Span8_26.orders model_adv350B1Span8_26.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B1Span8_26.orders model_adv350B1Span8_26.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B1Span8_26.caps j).Valid (71/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B1Span8_26_0_valid
    · exact cap_adv350B1Span8_26_1_valid
    · exact cap_adv350B1Span8_26_2_valid
    · exact cap_adv350B1Span8_26_3_valid
    · exact cap_adv350B1Span8_26_4_valid
    · exact cap_adv350B1Span8_26_5_valid
    · exact cap_adv350B1Span8_26_6_valid
    · exact cap_adv350B1Span8_26_7_valid
    · exact cap_adv350B1Span8_26_8_valid
    · exact cap_adv350B1Span8_26_9_valid
    · exact cap_adv350B1Span8_26_10_valid
    · exact cap_adv350B1Span8_26_11_valid
  have hExtra : model_adv350B1Span8_26.extra.eval (chartPoint p X)≤model_adv350B1Span8_26.extra.bound := by
    simp only [model_adv350B1Span8_26,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B1Span8_26.signs i (model_adv350B1Span8_26.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B1Span8_26 p (71/20 : ℝ) (18/5:ℚ) (18/13:ℚ) supportGridAdverse375BLowerB1Span8N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB1Span8N64,support_adv350B1Span8_26,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B1Span8_26 valid_adv350B1Span8_26
private def cap_adv350B1Span8_27_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(400000000543/400000000000:ℚ),(21561817/100000000:ℚ),(4669327/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_27_4_valid : cap_adv350B1Span8_27_4.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_27_4) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B1Span8_27 : ChartReplay 64 30 7 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB1Span8N64 (by decide) (18/13:ℚ) 277682308868052035761397889302610034472473886260950426101605062769271504188964369728023932782480170002824265665599309292653241264433791088528108962063996872865784854044049099637277279811732117715433737159779489619591751566440327087262627198105262736006014482363489755272972332570454380189028958093858969882792451022209793618042615881127640121127672225632843432201364364381775036784279490242343072108997671915526075475525832101908514816205866195569740880244369748307622369892061051114082139109428122458042721655632333198909491762324138700572511127203545238124708898586962098779347351647711386852794710901907089223035259369662545406436142472132809184691473858772416202854131084273491945651860618123930608752058249056094251900583118983774220483371401445377901076658265079661132896 j.val
  caps := ![cap_adv350B1Span8_26_0,cap_adv350B1Span8_26_6,cap_adv350B1Span8_26_10,cap_adv350B1Span8_26_9,cap_adv350B1Span8_27_4,cap_adv350B1Span8_26_7,cap_adv350B1Span8_26_11]
  extra := asRow 0 0

private def leaf_adv350B1Span8_27_0 : ReplayLeaf 30 7 := (decodeReplayLeaf 16 4116036534106579680203176896923851888805047496755152105041810459625786062494228320621405536389598794390237562206478278905047109482807344789447382202432276697783828909556285812703004792997912430991166354668014284439167726385512722106851392268873858 (-474071578019097777/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_27_1 : ReplayLeaf 30 7 := (decodeReplayLeaf 16 3848955805871215478131044183528094678271142845913914816208383925303193933349871299503185404062322894602445894470370210824809554439723049063664566615195890358335121398210868545061438168641035327192978943950997735665606895110941378227540015452807296 (-443310100997631891/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_27_2 : ReplayLeaf 30 7 := (decodeReplayLeaf 16 4004321271471395122542867178237389598824920855539123110805380308973143659322821990330044158932068995863581730168755543474836138960534491189708243700665683840376663840710248410707771695733104721350554779019075467482359852863411806322517455896113280 (-11530114462167123/2500000000000000:ℚ) true)
private def leaf_adv350B1Span8_27_3 : ReplayLeaf 30 7 := (decodeReplayLeaf 16 4013843560738586115626958249096597577598430071540225427733010174488883691696733629279703434947331471794422187369241096449825729905860974176826951442982949354413009445789024993134051276826313938152287446743188994723809603589210142550839081935974528 (-231150661780924749/50000000000000000:ℚ) true)
private def leaf_adv350B1Span8_27_4 : ReplayLeaf 30 7 := (decodeReplayLeaf 16 4090128302637732198443913025196167307096991317227393806288010706532863252470831219433612703975891857593776183052700367436431403212640566097597998299240879240430777884625985686688432378399634145616944454156701424753106377872280410282361571615563904 (-9421751115321039/2000000000000000:ℚ) true)

private def tree_adv350B1Span8_27 : ChartTree 30 7 :=
  .split 1 true
    (.split 2 false
      (.split 1 false
        (.split 2 true
          (.leaf leaf_adv350B1Span8_27_0)
          (.leaf leaf_adv350B1Span8_27_1))
        (.leaf leaf_adv350B1Span8_27_2))
      (.leaf leaf_adv350B1Span8_27_3))
    (.leaf leaf_adv350B1Span8_27_4)

private theorem support_adv350B1Span8_27 : ∀ j, ((model_adv350B1Span8_27.support j).witness).Valid supportGridAdverse375BLowerB1Span8N64 (18/13:ℚ) := by
  decide +kernel

private theorem leaf_adv350B1Span8_27_0_valid : leaf_adv350B1Span8_27_0.Valid model_adv350B1Span8_27 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_27) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false) leaf_adv350B1Span8_27_0 (by decide +kernel)
private theorem leaf_adv350B1Span8_27_1_valid : leaf_adv350B1Span8_27_1.Valid model_adv350B1Span8_27 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_27) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_adv350B1Span8_27_1 (by decide +kernel)
private theorem leaf_adv350B1Span8_27_2_valid : leaf_adv350B1Span8_27_2.Valid model_adv350B1Span8_27 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_27) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv350B1Span8_27_2 (by decide +kernel)
private theorem leaf_adv350B1Span8_27_3_valid : leaf_adv350B1Span8_27_3.Valid model_adv350B1Span8_27 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_27) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true) leaf_adv350B1Span8_27_3 (by decide +kernel)
private theorem leaf_adv350B1Span8_27_4_valid : leaf_adv350B1Span8_27_4.Valid model_adv350B1Span8_27 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_27) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B1Span8_27_4 (by decide +kernel)

private theorem valid_adv350B1Span8_27 : tree_adv350B1Span8_27.Valid model_adv350B1Span8_27 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350B1Span8_27_0_valid,leaf_adv350B1Span8_27_1_valid⟩,leaf_adv350B1Span8_27_2_valid⟩,leaf_adv350B1Span8_27_3_valid⟩,leaf_adv350B1Span8_27_4_valid⟩

theorem middlePrimal_replay_adv350B1Span8_27 (p : ℝ) (hpa : (71/20 : ℝ)≤p) (hpb : p≤(18/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,true],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B1Span8_27.orders model_adv350B1Span8_27.signs := by
    simpa only [model_adv350B1Span8_27,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B1Span8_27.orders model_adv350B1Span8_27.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B1Span8_27.orders model_adv350B1Span8_27.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B1Span8_27.caps j).Valid (71/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B1Span8_26_0_valid
    · exact cap_adv350B1Span8_26_6_valid
    · exact cap_adv350B1Span8_26_10_valid
    · exact cap_adv350B1Span8_26_9_valid
    · exact cap_adv350B1Span8_27_4_valid
    · exact cap_adv350B1Span8_26_7_valid
    · exact cap_adv350B1Span8_26_11_valid
  have hExtra : model_adv350B1Span8_27.extra.eval (chartPoint p X)≤model_adv350B1Span8_27.extra.bound := by
    simp only [model_adv350B1Span8_27,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B1Span8_27.signs i (model_adv350B1Span8_27.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B1Span8_27 p (71/20 : ℝ) (18/5:ℚ) (18/13:ℚ) supportGridAdverse375BLowerB1Span8N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB1Span8N64,support_adv350B1Span8_27,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B1Span8_27 valid_adv350B1Span8_27
private def model_adv350B1Span8_28 : ChartReplay 64 18 4 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB1Span8N64 (by decide) (18/13:ℚ) 1394894889866748271706716335032527326344725063934831112897159813226537886464270120281707634017950779031072634537520076560272120880794889470916792378080902881915316602896191544331178506702754937797826112868544081667659064060718022452731171678932188519142653281250303185805918246621001981930700672064888162618153630449085067735315094353628651053575807544651137617933066216086253234513137711506608343348936791610067264491863230427185395110856350314904428567576159718305 j.val
  caps := ![cap_adv350B1Span8_26_8,cap_adv350B1Span8_26_0,cap_adv350B1Span8_26_10,cap_adv350B1Span8_26_11]
  extra := asRow 0 0

private def leaf_adv350B1Span8_28_0 : ReplayLeaf 18 4 := (decodeReplayLeaf 16 4193995859270977085364801642113803404132398686436259969638908791789784496566024582912548396913528857752600446898308616037186927285666553616973067823609788403983918798402892994831366093685691406342537828716787136192163875098226244619334351735124098 (-473836918267606347/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_28_1 : ReplayLeaf 18 4 := (decodeReplayLeaf 16 3956501267355889099888001690514843391006940381698416552176004242220108402862012874421535838859015609208263276133475427350906833250113447777073072492259825175599801958942397323559269120991318165976824815068743969397320524928103675835799558858510464 (-91139366840173557/20000000000000000:ℚ) true)
private def leaf_adv350B1Span8_28_2 : ReplayLeaf 18 4 := (decodeReplayLeaf 16 3810200706907896676042873802445500175758620159353366187561278238392938341651326267077438385127245787425372617621881996429369368449610360085744111023287398245481115659876862840013951083197515840646815613739690270074762045606978861249196199507976322 (-219423208762705719/50000000000000000:ℚ) true)

private def tree_adv350B1Span8_28 : ChartTree 18 4 :=
  .split 1 true
    (.split 1 false
      (.leaf leaf_adv350B1Span8_28_0)
      (.leaf leaf_adv350B1Span8_28_1))
    (.leaf leaf_adv350B1Span8_28_2)

private theorem support_adv350B1Span8_28 : ∀ j, ((model_adv350B1Span8_28.support j).witness).Valid supportGridAdverse375BLowerB1Span8N64 (18/13:ℚ) := by
  decide +kernel

private theorem leaf_adv350B1Span8_28_0_valid : leaf_adv350B1Span8_28_0.Valid model_adv350B1Span8_28 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_28) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) leaf_adv350B1Span8_28_0 (by decide +kernel)
private theorem leaf_adv350B1Span8_28_1_valid : leaf_adv350B1Span8_28_1.Valid model_adv350B1Span8_28 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_28) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_adv350B1Span8_28_1 (by decide +kernel)
private theorem leaf_adv350B1Span8_28_2_valid : leaf_adv350B1Span8_28_2.Valid model_adv350B1Span8_28 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_28) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B1Span8_28_2 (by decide +kernel)

private theorem valid_adv350B1Span8_28 : tree_adv350B1Span8_28.Valid model_adv350B1Span8_28 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv350B1Span8_28_0_valid,leaf_adv350B1Span8_28_1_valid⟩,leaf_adv350B1Span8_28_2_valid⟩

theorem middlePrimal_replay_adv350B1Span8_28 (p : ℝ) (hpa : (71/20 : ℝ)≤p) (hpb : p≤(18/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B1Span8_28.orders model_adv350B1Span8_28.signs := by
    simpa only [model_adv350B1Span8_28,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B1Span8_28.orders model_adv350B1Span8_28.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B1Span8_28.orders model_adv350B1Span8_28.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B1Span8_28.caps j).Valid (71/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B1Span8_26_8_valid
    · exact cap_adv350B1Span8_26_0_valid
    · exact cap_adv350B1Span8_26_10_valid
    · exact cap_adv350B1Span8_26_11_valid
  have hExtra : model_adv350B1Span8_28.extra.eval (chartPoint p X)≤model_adv350B1Span8_28.extra.bound := by
    simp only [model_adv350B1Span8_28,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B1Span8_28.signs i (model_adv350B1Span8_28.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B1Span8_28 p (71/20 : ℝ) (18/5:ℚ) (18/13:ℚ) supportGridAdverse375BLowerB1Span8N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB1Span8N64,support_adv350B1Span8_28,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B1Span8_28 valid_adv350B1Span8_28
private def model_adv350B1Span8_29 : ChartReplay 64 28 7 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB1Span8N64 (by decide) (18/13:ℚ) 41958976340152536008850843401810496779495737412070168750384285323688707790278658578430283007435844740977779409625271966223050927798176197197042513720919787099041767297026000420674228950083431160229946690213353191280682167038404000148682976685003698453674753754106923273240704846173494258680540128664186924017039306569502787155221228777227924105021461155051327029238092982135007935573689025525002981162753754053779541596398857800864627768231437011117273774767228275899803038011186234471511784564415215143105530311296102455506887480306325252797588989418595442685506571280674802471301703485713079201456749156490373410547159492082820154586529992191390875489190996856865933131896469601426159662317751656787013974580740663660303106 j.val
  caps := ![cap_adv350B1Span8_26_0,cap_adv350B1Span8_26_8,cap_adv350B1Span8_26_6,cap_adv350B1Span8_26_10,cap_adv350B1Span8_26_9,cap_adv350B1Span8_26_11,cap_adv350B1Span8_26_7]
  extra := asRow 0 0

private def leaf_adv350B1Span8_29_0 : ReplayLeaf 28 7 := (decodeReplayLeaf 16 4126097708337059650433838514488992400392531304110115916914969233175147307983682640737289125543468547513945030808448007833550947888150082759310618208575080960015579013635149705161962303456087460222401521062048724023093892458175837386713364013420674 (-475230392576250063/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_29_1 : ReplayLeaf 28 7 := (decodeReplayLeaf 16 3878184187589009309692608296481638397976860573079396532718567848883452699334997230282030505887508824518996433141983496678878488202576171138967456926860622615762247313262035415471151135185982768208444933156736356180709164068330234071364637005902081 (-2233382611115802769641/500000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_29_2 : ReplayLeaf 28 7 := (decodeReplayLeaf 16 4018194231780589984275517664600048504784822192312599268478904644899020692018914498458331918095964982051792729875895329861988166704191891123765801922239260439284377425284609199132413997787373854086384794663542986762173669323047513932251752767205504 (-92560483830377403/20000000000000000:ℚ) true)
private def leaf_adv350B1Span8_29_3 : ReplayLeaf 28 7 := (decodeReplayLeaf 16 3917745386984627890698902829467873263319817339759788503348102055791936294508906209045010206060887717977846074163139900833995775551759336998189102769825899875342517022461732362407466169115044596193131104275255572412099195378234070395731745742733442 (-18049322359007151/4000000000000000:ℚ) true)
private def leaf_adv350B1Span8_29_4 : ReplayLeaf 28 7 := (decodeReplayLeaf 16 4094415471261034836270805304318153252167559477244229442471741756287811922011030193834601719519589335432360464459045469439810848307386647934992896697833835068661659893060342076120675047729725783408455827050961800363355660968922932908685062670909570 (-235790665636573809/50000000000000000:ℚ) true)

private def tree_adv350B1Span8_29 : ChartTree 28 7 :=
  .split 2 false
    (.split 1 true
      (.split 1 false
        (.split 2 true
          (.leaf leaf_adv350B1Span8_29_0)
          (.leaf leaf_adv350B1Span8_29_1))
        (.leaf leaf_adv350B1Span8_29_2))
      (.leaf leaf_adv350B1Span8_29_3))
    (.leaf leaf_adv350B1Span8_29_4)

private theorem support_adv350B1Span8_29 : ∀ j, ((model_adv350B1Span8_29.support j).witness).Valid supportGridAdverse375BLowerB1Span8N64 (18/13:ℚ) := by
  decide +kernel

private theorem leaf_adv350B1Span8_29_0_valid : leaf_adv350B1Span8_29_0.Valid model_adv350B1Span8_29 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_29) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false) leaf_adv350B1Span8_29_0 (by decide +kernel)
private theorem leaf_adv350B1Span8_29_1_valid : leaf_adv350B1Span8_29_1.Valid model_adv350B1Span8_29 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_29) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true true) leaf_adv350B1Span8_29_1 (by decide +kernel)
private theorem leaf_adv350B1Span8_29_2_valid : leaf_adv350B1Span8_29_2.Valid model_adv350B1Span8_29 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_29) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false true) leaf_adv350B1Span8_29_2 (by decide +kernel)
private theorem leaf_adv350B1Span8_29_3_valid : leaf_adv350B1Span8_29_3.Valid model_adv350B1Span8_29 (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_29) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true) leaf_adv350B1Span8_29_3 (by decide +kernel)
private theorem leaf_adv350B1Span8_29_4_valid : leaf_adv350B1Span8_29_4.Valid model_adv350B1Span8_29 ((tailRatioRanges (1:ℚ)).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_29) (R:=(tailRatioRanges (1:ℚ)).bisect 2 false true) leaf_adv350B1Span8_29_4 (by decide +kernel)

private theorem valid_adv350B1Span8_29 : tree_adv350B1Span8_29.Valid model_adv350B1Span8_29 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350B1Span8_29_0_valid,leaf_adv350B1Span8_29_1_valid⟩,leaf_adv350B1Span8_29_2_valid⟩,leaf_adv350B1Span8_29_3_valid⟩,leaf_adv350B1Span8_29_4_valid⟩

theorem middlePrimal_replay_adv350B1Span8_29 (p : ℝ) (hpa : (71/20 : ℝ)≤p) (hpb : p≤(18/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B1Span8_29.orders model_adv350B1Span8_29.signs := by
    simpa only [model_adv350B1Span8_29,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B1Span8_29.orders model_adv350B1Span8_29.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B1Span8_29.orders model_adv350B1Span8_29.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B1Span8_29.caps j).Valid (71/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B1Span8_26_0_valid
    · exact cap_adv350B1Span8_26_8_valid
    · exact cap_adv350B1Span8_26_6_valid
    · exact cap_adv350B1Span8_26_10_valid
    · exact cap_adv350B1Span8_26_9_valid
    · exact cap_adv350B1Span8_26_11_valid
    · exact cap_adv350B1Span8_26_7_valid
  have hExtra : model_adv350B1Span8_29.extra.eval (chartPoint p X)≤model_adv350B1Span8_29.extra.bound := by
    simp only [model_adv350B1Span8_29,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B1Span8_29.signs i (model_adv350B1Span8_29.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B1Span8_29 p (71/20 : ℝ) (18/5:ℚ) (18/13:ℚ) supportGridAdverse375BLowerB1Span8N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB1Span8N64,support_adv350B1Span8_29,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B1Span8_29 valid_adv350B1Span8_29
private def model_adv350B1Span8_30 : ChartReplay 64 23 5 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB1Span8N64 (by decide) (18/13:ℚ) 4363314642453631251496996039680872163582215066234423532707742981413206301971684517117998635785677720588144035690187360175437865380661261685188298252892064667241519242827756411362607115456847644815649497126913423918985485844091476648945919112894119518868740531383595922394545555007360690446026680175081817957629002834525442427072550603898396811737012227607746785025561243826968598490119045943284532780082687164824811619535840829934775801182585022922643859940507162960605237327097186734480177150329044018142225822368055487134865526367717076266894052578361129072628866485623948164111619412482591649 j.val
  caps := ![cap_adv350B1Span8_26_0,cap_adv350B1Span8_26_8,cap_adv350B1Span8_26_10,cap_adv350B1Span8_27_4,cap_adv350B1Span8_26_11]
  extra := asRow 0 0

private def leaf_adv350B1Span8_30_0 : ReplayLeaf 23 5 := (decodeReplayLeaf 16 4121931215146833102877405449791194802128049288145985366700237117983870909425863723266293719682860707223579725038200240482148450402971811750774746601970173160533997232063117031103261596790932580854004954604365513403386538406396457428188171149439110 (-474750510232187193/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_30_1 : ReplayLeaf 23 5 := (decodeReplayLeaf 16 3963159566283365102676433527128002911417745103410983039964651694410985070509811457273972799168597563109186242993184644636718869470933353256613370939363148246506699927430887851025331029552540005195384783986203791012731270251265321309797734167560320 (-114115929533985807/25000000000000000:ℚ) true)
private def leaf_adv350B1Span8_30_2 : ReplayLeaf 23 5 := (decodeReplayLeaf 16 3999841069039646531160791292789296104776152654173213118929169493360252451662303228792619589922801355443572666053259672685871007674460719468953074030336536211101600771372499593478990493645984629385607471775940386015053723330902407405117035169296518 (-460688568394974903/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_30_3 : ReplayLeaf 23 5 := (decodeReplayLeaf 16 3806842632326862446196363350498627631373823511274297163436390690827605746837975887732382613281550269904642431947084886790448724945079077849303921641782023343485193340907263954302035767856709136220917985928758535605908511991197326502342366774198400 (-438459641489360469/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_30_4 : ReplayLeaf 23 5 := (decodeReplayLeaf 16 3870780295250825389948834763273674944190598246814203634438066083518866607528651395975481470392321613332614813467836317799902147746446525075030334178767202433242329317765009827827772510030375663852879868584868872645430996058965761058764836423323776 (-445823768082135291/100000000000000000:ℚ) true)

private def tree_adv350B1Span8_30 : ChartTree 23 5 :=
  .split 2 true
    (.split 1 true
      (.split 2 false
        (.split 1 false
          (.leaf leaf_adv350B1Span8_30_0)
          (.leaf leaf_adv350B1Span8_30_1))
        (.leaf leaf_adv350B1Span8_30_2))
      (.leaf leaf_adv350B1Span8_30_3))
    (.leaf leaf_adv350B1Span8_30_4)

private theorem support_adv350B1Span8_30 : ∀ j, ((model_adv350B1Span8_30.support j).witness).Valid supportGridAdverse375BLowerB1Span8N64 (18/13:ℚ) := by
  decide +kernel

private theorem leaf_adv350B1Span8_30_0_valid : leaf_adv350B1Span8_30_0.Valid model_adv350B1Span8_30 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_30) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false) leaf_adv350B1Span8_30_0 (by decide +kernel)
private theorem leaf_adv350B1Span8_30_1_valid : leaf_adv350B1Span8_30_1.Valid model_adv350B1Span8_30 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_30) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv350B1Span8_30_1 (by decide +kernel)
private theorem leaf_adv350B1Span8_30_2_valid : leaf_adv350B1Span8_30_2.Valid model_adv350B1Span8_30 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_30) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_adv350B1Span8_30_2 (by decide +kernel)
private theorem leaf_adv350B1Span8_30_3_valid : leaf_adv350B1Span8_30_3.Valid model_adv350B1Span8_30 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_30) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) leaf_adv350B1Span8_30_3 (by decide +kernel)
private theorem leaf_adv350B1Span8_30_4_valid : leaf_adv350B1Span8_30_4.Valid model_adv350B1Span8_30 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_30) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv350B1Span8_30_4 (by decide +kernel)

private theorem valid_adv350B1Span8_30 : tree_adv350B1Span8_30.Valid model_adv350B1Span8_30 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350B1Span8_30_0_valid,leaf_adv350B1Span8_30_1_valid⟩,leaf_adv350B1Span8_30_2_valid⟩,leaf_adv350B1Span8_30_3_valid⟩,leaf_adv350B1Span8_30_4_valid⟩

theorem middlePrimal_replay_adv350B1Span8_30 (p : ℝ) (hpa : (71/20 : ℝ)≤p) (hpb : p≤(18/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B1Span8_30.orders model_adv350B1Span8_30.signs := by
    simpa only [model_adv350B1Span8_30,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B1Span8_30.orders model_adv350B1Span8_30.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B1Span8_30.orders model_adv350B1Span8_30.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B1Span8_30.caps j).Valid (71/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B1Span8_26_0_valid
    · exact cap_adv350B1Span8_26_8_valid
    · exact cap_adv350B1Span8_26_10_valid
    · exact cap_adv350B1Span8_27_4_valid
    · exact cap_adv350B1Span8_26_11_valid
  have hExtra : model_adv350B1Span8_30.extra.eval (chartPoint p X)≤model_adv350B1Span8_30.extra.bound := by
    simp only [model_adv350B1Span8_30,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B1Span8_30.signs i (model_adv350B1Span8_30.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B1Span8_30 p (71/20 : ℝ) (18/5:ℚ) (18/13:ℚ) supportGridAdverse375BLowerB1Span8N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB1Span8N64,support_adv350B1Span8_30,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B1Span8_30 valid_adv350B1Span8_30
private def cap_adv350B1Span8_31_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3380962111371/5000000000000:ℚ),(36921651/100000000:ℚ),(36921651/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_31_7_valid : cap_adv350B1Span8_31_7.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_31_7) (p:=(71/20:ℚ)) (caps:=![⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B1Span8_31 : ChartReplay 64 68 9 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB1Span8N64 (by decide) (18/13:ℚ) 75186079664858721079195483837843457560205350462740166156513273801291102557429318998895043696363375249161887393687833371364715419011377448605479137598431986796175910441619526431920617340243755417164595671308291020255403465804463229228585606836278083611533460909210440763232491226663717780959321854427655070390116396961283540620194258029752286410225530771879922469499029189566172896150795972961147506219489648169540092863981202569094547243013076545064479472553834868354806388809944286735442459071311474276278550910202787187090381417121355189257858006465251645834032700360232691102598919262362382213078849839917588111089922183770760363618710422634373421647049286186713642897762235682986109765297648906381754398653495495364001681869468686124543126571142712713727378342904629657659986473268063811027382445091052794817794381495987577475987558970599417926591279832725569285561786019252301413623090427246189492294680380119523129373609892293907387023651390637369254115749562017382935000129403639602457604095525839677395069630302605331124380908400481660910478678253231637411507271941649511220563056732149435914905538487689184963398803982900046701532034464104461129142191117301101261951908766739172665488821890117657387649986635043224212515550789338324081507718584271221382929433536226191243000953323294569511152326427944971478500122614725746204128612456356476743004075526667245578361410326166036140214884981170415577458203055246408650939640338533702332179897438098408380787016189900932150249236093253284468331431965260155405770218105031434997874571817190405162405149681897272306102179659899393705652057801278688918494709771706856667335739725121275157849900567097617686602940283118453291072914643571971370045252385954685503486899324348607203713334015229528088392765541283 j.val
  caps := ![cap_adv350B1Span8_26_0,cap_adv350B1Span8_26_10,cap_adv350B1Span8_27_4,cap_adv350B1Span8_26_6,cap_adv350B1Span8_26_11,cap_adv350B1Span8_26_9,cap_adv350B1Span8_26_8,cap_adv350B1Span8_31_7,cap_adv350B1Span8_26_7]
  extra := asRow 0 0

private def leaf_adv350B1Span8_31_0 : ReplayLeaf 68 9 := (decodeReplayLeaf 16 4124278668790383818253452721307688640122912826484584316444671130369593942177470655140271724649705762908726609797676449838261740850185725224816090285018401837955789933729810527267999960261347108755994306455051987104626506854222287150489361457381632 (-1484440257639198129/312500000000000000:ℚ) true)
private def leaf_adv350B1Span8_31_1 : ReplayLeaf 68 9 := (decodeReplayLeaf 16 3799931547930359825889227219364153109766461851223298292978581874911779256408398578858692960840026374620253957866542907919087547989987734177831969641696172061888218732252489142198342814149786813431223209514368977348023327729628352956508638823387264 (-437663647999509303/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_31_2 : ReplayLeaf 68 9 := (decodeReplayLeaf 16 3970634228134103349363098289913528787254673403501191659780852629456013256199546469454569010870321885918952435021251270984268247630801067879790873910217010845526609938452451320212863342651034053952786765426181715121388920320800371248712733991993602 (-457324617018745437/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_31_3 : ReplayLeaf 68 9 := (decodeReplayLeaf 16 3996695381137072792165269545709935055724928652343588284178267650230678877820079713525306324729302418462219049146571061753337549300112207663847164634576273363134859999129936107264432515418777385861961351178871338013664841049383011933294542272430338 (-230163126983595111/50000000000000000:ℚ) true)
private def leaf_adv350B1Span8_31_4 : ReplayLeaf 68 9 := (decodeReplayLeaf 16 4099300937898100460819687772149383961152049566710682041658335198260777342192824120622106476825473519825995960806884190970342019126342994927184012065251922106979048822578325311063678562131355992806281797502487428108952534454295703405678084615143682 (-18885761373162867/4000000000000000:ℚ) true)
private def leaf_adv350B1Span8_31_5 : ReplayLeaf 68 9 := (decodeReplayLeaf 16 4099631473457293364626326909019184083675682411151018966731720816168381927874665628779792326418142201624499141225511872652394478978315000510474920153148183192803323502077653350442880681062427263894849806059317172951781049916650675063878781763682564 (-94436420687875911/20000000000000000:ℚ) true)
private def leaf_adv350B1Span8_31_6 : ReplayLeaf 68 9 := (decodeReplayLeaf 16 4113804911166868665627031517353598295344479228591430028950836646231932591204910809007530481354876391476183134471058130627479264063288339246802083323793421745600456192053100016541309595739850139584026680353725422826198659568009913022570184059224325 (-236907275510637519/50000000000000000:ℚ) true)
private def leaf_adv350B1Span8_31_7 : ReplayLeaf 68 9 := (decodeReplayLeaf 16 4085102364899743454577826237970256556116407278265863743288582904360907080016132464769316561357617053969173255956430297089268440021363575782419394765326721328972904589837562259597275346067893756418382290489423138601211979603903640795988222898438400 (-11762717174728203819/2500000000000000000:ℚ) true)
private def leaf_adv350B1Span8_31_8 : ReplayLeaf 68 9 := (decodeReplayLeaf 16 3459042854453693684624368780505868869334158755099543585481184772184250572436948718472192622119725116202588028687546455292221090501082628789133645913276136334528370119380576368212797671369146832364698876736270933111547412348924393606743286403039362 (-231548002320810691401/50000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_31_9 : ReplayLeaf 68 9 := (decodeReplayLeaf 16 3775852722686877074167312221298419517516889119440376210332884059303170661419834887147438023498358492737211898921086433441031127862171354702219371014192756581476858796877899559542649191257471407793081846510046370111563119270954379369038512455254280 (-189868072452969/40000000000000:ℚ) true)
private def leaf_adv350B1Span8_31_10 : ReplayLeaf 68 9 := (decodeReplayLeaf 16 3459042854453693684624368780505868869334158755099543585481184772184250572436948718472192622119725116202588028687546455292221090501082628789133645913276136334528370119380576326413036473089777709806462353290483761163273972278064960180244411649142912 (-231548001145697709/50000000000000000:ℚ) true)
private def leaf_adv350B1Span8_31_11 : ReplayLeaf 68 9 := (decodeReplayLeaf 16 2197351742561605663687984800765774289080025587770735468740812369033928631567042975441723554479098239636887928931027879915574940845069252803247131825455488114240834402574425030717368936496788850743639157958437587897870443939013462096719520982991111 (-23411830801901159877/5000000000000000000:ℚ) true)

private def tree_adv350B1Span8_31 : ChartTree 68 9 :=
  .split 2 false
    (.split 0 true
      (.split 1 true
        (.split 2 true
          (.split 1 false
            (.split 0 false
              (.leaf leaf_adv350B1Span8_31_0)
              (.leaf leaf_adv350B1Span8_31_1))
            (.leaf leaf_adv350B1Span8_31_2))
          (.leaf leaf_adv350B1Span8_31_3))
        (.leaf leaf_adv350B1Span8_31_4))
      (.leaf leaf_adv350B1Span8_31_5))
    (.split 0 false
      (.split 2 true
        (.leaf leaf_adv350B1Span8_31_6)
        (.split 0 true
          (.leaf leaf_adv350B1Span8_31_7)
          (.leaf leaf_adv350B1Span8_31_8)))
      (.split 2 true
        (.leaf leaf_adv350B1Span8_31_9)
        (.split 0 true
          (.leaf leaf_adv350B1Span8_31_10)
          (.leaf leaf_adv350B1Span8_31_11))))

private theorem support_adv350B1Span8_31 : ∀ j, ((model_adv350B1Span8_31.support j).witness).Valid supportGridAdverse375BLowerB1Span8N64 (18/13:ℚ) := by
  decide +kernel

private theorem leaf_adv350B1Span8_31_0_valid : leaf_adv350B1Span8_31_0.Valid model_adv350B1Span8_31 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_31) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false) leaf_adv350B1Span8_31_0 (by decide +kernel)
private theorem leaf_adv350B1Span8_31_1_valid : leaf_adv350B1Span8_31_1.Valid model_adv350B1Span8_31 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_31) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true) leaf_adv350B1Span8_31_1 (by decide +kernel)
private theorem leaf_adv350B1Span8_31_2_valid : leaf_adv350B1Span8_31_2.Valid model_adv350B1Span8_31 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_31) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_adv350B1Span8_31_2 (by decide +kernel)
private theorem leaf_adv350B1Span8_31_3_valid : leaf_adv350B1Span8_31_3.Valid model_adv350B1Span8_31 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_31) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true) leaf_adv350B1Span8_31_3 (by decide +kernel)
private theorem leaf_adv350B1Span8_31_4_valid : leaf_adv350B1Span8_31_4.Valid model_adv350B1Span8_31 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_31) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 true true) leaf_adv350B1Span8_31_4 (by decide +kernel)
private theorem leaf_adv350B1Span8_31_5_valid : leaf_adv350B1Span8_31_5.Valid model_adv350B1Span8_31 (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_31) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true true) leaf_adv350B1Span8_31_5 (by decide +kernel)
private theorem leaf_adv350B1Span8_31_6_valid : leaf_adv350B1Span8_31_6.Valid model_adv350B1Span8_31 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_31) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false) leaf_adv350B1Span8_31_6 (by decide +kernel)
private theorem leaf_adv350B1Span8_31_7_valid : leaf_adv350B1Span8_31_7.Valid model_adv350B1Span8_31 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_31) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true false) leaf_adv350B1Span8_31_7 (by decide +kernel)
private theorem leaf_adv350B1Span8_31_8_valid : leaf_adv350B1Span8_31_8.Valid model_adv350B1Span8_31 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_31) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true true) leaf_adv350B1Span8_31_8 (by decide +kernel)
private theorem leaf_adv350B1Span8_31_9_valid : leaf_adv350B1Span8_31_9.Valid model_adv350B1Span8_31 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_31) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true false) leaf_adv350B1Span8_31_9 (by decide +kernel)
private theorem leaf_adv350B1Span8_31_10_valid : leaf_adv350B1Span8_31_10.Valid model_adv350B1Span8_31 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_31) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true false) leaf_adv350B1Span8_31_10 (by decide +kernel)
private theorem leaf_adv350B1Span8_31_11_valid : leaf_adv350B1Span8_31_11.Valid model_adv350B1Span8_31 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_31) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true true) leaf_adv350B1Span8_31_11 (by decide +kernel)

private theorem valid_adv350B1Span8_31 : tree_adv350B1Span8_31.Valid model_adv350B1Span8_31 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_adv350B1Span8_31_0_valid,leaf_adv350B1Span8_31_1_valid⟩,leaf_adv350B1Span8_31_2_valid⟩,leaf_adv350B1Span8_31_3_valid⟩,leaf_adv350B1Span8_31_4_valid⟩,leaf_adv350B1Span8_31_5_valid⟩,⟨⟨leaf_adv350B1Span8_31_6_valid,⟨leaf_adv350B1Span8_31_7_valid,leaf_adv350B1Span8_31_8_valid⟩⟩,⟨leaf_adv350B1Span8_31_9_valid,⟨leaf_adv350B1Span8_31_10_valid,leaf_adv350B1Span8_31_11_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350B1Span8_31 (p : ℝ) (hpa : (71/20 : ℝ)≤p) (hpb : p≤(18/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B1Span8_31.orders model_adv350B1Span8_31.signs := by
    simpa only [model_adv350B1Span8_31,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B1Span8_31.orders model_adv350B1Span8_31.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B1Span8_31.orders model_adv350B1Span8_31.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B1Span8_31.caps j).Valid (71/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B1Span8_26_0_valid
    · exact cap_adv350B1Span8_26_10_valid
    · exact cap_adv350B1Span8_27_4_valid
    · exact cap_adv350B1Span8_26_6_valid
    · exact cap_adv350B1Span8_26_11_valid
    · exact cap_adv350B1Span8_26_9_valid
    · exact cap_adv350B1Span8_26_8_valid
    · exact cap_adv350B1Span8_31_7_valid
    · exact cap_adv350B1Span8_26_7_valid
  have hExtra : model_adv350B1Span8_31.extra.eval (chartPoint p X)≤model_adv350B1Span8_31.extra.bound := by
    simp only [model_adv350B1Span8_31,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B1Span8_31.signs i (model_adv350B1Span8_31.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B1Span8_31 p (71/20 : ℝ) (18/5:ℚ) (18/13:ℚ) supportGridAdverse375BLowerB1Span8N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB1Span8N64,support_adv350B1Span8_31,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B1Span8_31 valid_adv350B1Span8_31
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (71/20 : ℝ)≤p) (hb : p≤(18/5 : ℝ))
    (i : Fin 6) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 6 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 6 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,true],![false,false,true]],![![true,true,true],![true,false,true],![true,true,false]],![![true,true,true],![true,false,true],![false,true,false]],![![true,true,true],![true,false,true],![true,false,false]],![![true,true,true],![true,false,true],![false,false,false]],![![true,true,true],![true,false,false],![true,true,true]]]
    OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B1Span8_26 p ha hb X h
  · exact middlePrimal_replay_adv350B1Span8_27 p ha hb X h
  · exact middlePrimal_replay_adv350B1Span8_28 p ha hb X h
  · exact middlePrimal_replay_adv350B1Span8_29 p ha hb X h
  · exact middlePrimal_replay_adv350B1Span8_30 p ha hb X h
  · exact middlePrimal_replay_adv350B1Span8_31 p ha hb X h

#print axioms solution
