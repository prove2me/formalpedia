-- Prove2me | solution 1 for Hlawka350.advB1Span8p9
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T02:59:28.675451+00:00
-- url     : https://prove2.me/submissions/3d09c31d-1479-4321-91f5-f7501cccf8f5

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
private def cap_adv350B1Span8_10_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(819191/100000000:ℚ),(819191/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_10_0_valid : cap_adv350B1Span8_10_0.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_10_0) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2277912577/312500000000:ℚ)⟩,⟨(2277912577/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/312500000000:ℚ),(2277912577/312500000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_10_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(400000000543/400000000000:ℚ),(4669327/100000000:ℚ),(4669327/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_10_1_valid : cap_adv350B1Span8_10_1.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_10_1) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_10_2 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9807493171543/10000000000000:ℚ),(1064933/12500000:ℚ),(814943/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_10_2_valid : cap_adv350B1Span8_10_2.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_10_2) (p:=(71/20:ℚ)) (caps:=![⟨(2277912577/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/312500000000:ℚ),(2277912577/312500000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(2277912577/312500000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_10_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(400000000543/400000000000:ℚ),(4669327/100000000:ℚ),(819191/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_10_3_valid : cap_adv350B1Span8_10_3.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_10_3) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2277912577/312500000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(2277912577/312500000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_10_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4903746592293/5000000000000:ℚ),(4645997/100000000:ℚ),(1064933/12500000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_10_4_valid : cap_adv350B1Span8_10_4.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_10_4) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(2277912577/312500000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(2277912577/312500000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_10_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4155375536371/5000000000000:ℚ),(4412459/100000000:ℚ),(19227153/50000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_10_5_valid : cap_adv350B1Span8_10_5.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_10_5) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_10_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(166215021421/200000000000:ℚ),(19227153/50000000:ℚ),(4133411/20000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_10_6_valid : cap_adv350B1Span8_10_6.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_10_6) (p:=(71/20:ℚ)) (caps:=![⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_10_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4155375536371/5000000000000:ℚ),(19227153/50000000:ℚ),(4412459/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_10_7_valid : cap_adv350B1Span8_10_7.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_10_7) (p:=(71/20:ℚ)) (caps:=![⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_10_8 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(400000000543/400000000000:ℚ),(21561817/100000000:ℚ),(4669327/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_10_8_valid : cap_adv350B1Span8_10_8.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_10_8) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_10_9 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(166215021421/200000000000:ℚ),(4133411/20000000:ℚ),(19227153/50000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_10_9_valid : cap_adv350B1Span8_10_9.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_10_9) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_10_10 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(21561817/100000000:ℚ),(21561817/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_10_10_valid : cap_adv350B1Span8_10_10.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_10_10) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B1Span8_10 : ChartReplay 64 71 11 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,true,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB1Span8N64 (by decide) (18/13:ℚ) 61817854203984466454721254925977243963398406073357602822807815378288211417039644369951817433511396793658838191808357754043566289458446463780235393647213697544820886492465689340357080683155661442741368589300115216205669240926534208280217787050558318867012891653896370099449451519712016815772008232204903388780639649036754170449086233298989495020597132077512121838202126784173106883603432351484615490330754457036536519632201452902646417508572746667782207420037573306797273295510281637388383712258732175864269813624153357399530662350348664216388750630984742380316263507448702092246532819901174257074168584492970217857474363138805300959471016624206907991700484648162283895026737493236852964356697262006668750416486876446761035042618865181939377373581017601273205404403001409771228883101199270559861865905164821972755446321519375013222359522756486457452320030063930552458309824623132553741299086164496046092808434752494052641581949730416383814159854974105892730223698797554896279804859518895678847343555490405844996923864180789137040243920161751983647838834851192411836591500200022456196571323335108795617206590162341739073774200731141562789255418995977373123603274751197999138281723324570936783848971117510342390420951171547517329982488939305394034879132772281070338054540119079145587897437466146293241599292645592029160787969514583251760174591723327747166028366428570548626047934183469336415594487351536384644493443338327743621312031914427623411467710403344902969062250339531405074039549688216454355328212789257176238568008573345077552906154835878367754652141819137784255977071865236742295761426111023417080708377827459545216954121609896490635584671416905161335830868167106727847086983755288156854108159204979253625782299771189137153394338689450601479799289903089180678926427757342227235532971307098693811790177135768349894360552537948425121 j.val
  caps := ![cap_adv350B1Span8_10_0,cap_adv350B1Span8_10_1,cap_adv350B1Span8_10_2,cap_adv350B1Span8_10_3,cap_adv350B1Span8_10_4,cap_adv350B1Span8_10_5,cap_adv350B1Span8_10_6,cap_adv350B1Span8_10_7,cap_adv350B1Span8_10_8,cap_adv350B1Span8_10_9,cap_adv350B1Span8_10_10]
  extra := asRow 0 0

private def leaf_adv350B1Span8_10_0 : ReplayLeaf 71 11 := (decodeReplayLeaf 16 4121674001699471176341178426597714796052825724551530057118056944117976359301438233349065367620751491498076622762958848053976987329814127718747374462136616530609039561710720266486037267897526081867228701280896910777662411164764337989526897119297792 (-237360438393601473/50000000000000000:ℚ) true)
private def leaf_adv350B1Span8_10_1 : ReplayLeaf 71 11 := (decodeReplayLeaf 16 4107833209350528609121580571912405140883560531396653646086413084319344183375767586906266164680037280836326991151096224095361609310038220998539668199184945185907839684676851437249523264018956634192580568554118439244778409911431329124312615177257216 (-236563375068962463/50000000000000000:ℚ) true)
private def leaf_adv350B1Span8_10_2 : ReplayLeaf 71 11 := (decodeReplayLeaf 16 4120184013036899476940207065214584493361069411750078072250619508429633890152937622981690146624135749627654384976448003796292770955807333009210580888777215051762648117529372081902065845078361531324780326291116875705086868942218278151240678571257984 (-474549271762485147/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_10_3 : ReplayLeaf 71 11 := (decodeReplayLeaf 16 3975566292731404194900039042760422540447845027638791414406063706497583961149049601824751591848680403714804181565617373487629325473900228059011735615270365882773206687833229966335928877502792536777166139363179206814471479224494302454873103397912835 (-457892677440581271/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_10_4 : ReplayLeaf 71 11 := (decodeReplayLeaf 16 4086114288183796169809632107840912951814465125085504855314377952051319238231003802152496353470402455633916728919760094518889429659550128631720863507511747827769724633430979379538219483069406567848253204551232088337111880111044536690351853427187842 (-94125047107339167/20000000000000000:ℚ) true)
private def leaf_adv350B1Span8_10_5 : ReplayLeaf 71 11 := (decodeReplayLeaf 16 3812781983854430387840195735311391718670337263052001090366971163719228879288625903765396336380995570857718762380436354092216547948915758005999615852532654358594100495108830890406635751350516393199114796058585946231485169201020217520870695172518018 (-439143711992900457/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_10_6 : ReplayLeaf 71 11 := (decodeReplayLeaf 16 3934145134059913566717923604559813017635523869425257167627513123500500451428215450375117460327563113167644522485590088687356920498535651311043964610203387104568419562049547173097986754335795317089555856105563948007478704046602026861547541425946754 (-1416006025342533/312500000000000:ℚ) true)
private def leaf_adv350B1Span8_10_7 : ReplayLeaf 71 11 := (decodeReplayLeaf 16 4106476711211271757383334562468129497333971636285024391592084486241739727398394764083923658912184151166493947780944269353500124753205642286269942099372597256805679449964993827690991804892603698461240422847637911691496972740407040960062754974593154 (-94594102560627021/20000000000000000:ℚ) true)
private def leaf_adv350B1Span8_10_8 : ReplayLeaf 71 11 := (decodeReplayLeaf 16 4068237107066862885074367626145777296163788487991104159427569481166409986358712705175711439460274296953267119314266486914208135112604513410177550305090390356212432805832198579903518910159996779088411993896938690115204635583589990946625577744957697 (-468566192141154897/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_10_9 : ReplayLeaf 71 11 := (decodeReplayLeaf 16 3931281352095648954323324330396206595564359616529572111598568022531494944153495094766495333540534550937554414188589828634527086288192394085822447558132148517592586583280782741482372431743942045127757089202269085950825835673136966731964484358836354 (-236684673687597819/50000000000000000:ℚ) true)
private def leaf_adv350B1Span8_10_10 : ReplayLeaf 71 11 := (decodeReplayLeaf 16 4040189536936179719887223999219640835431792104728952799433317609752510179925444660536686612612627063986421832259165005334940099637124326414448427909556579955632961794334836447639715679090522101915697802339900850103610495715876231326017354963542280 (-46533577170032601/10000000000000000:ℚ) true)
private def leaf_adv350B1Span8_10_11 : ReplayLeaf 71 11 := (decodeReplayLeaf 16 4121023896339196729208289899410013809959939642165609313819456388526281827211351414976939523660331632426276056917363596716322448746195191830337395636492230811418996501422902000911420692965873057073822777691228466754158505190991107376409373087060098 (-474646008819743157/100000000000000000:ℚ) true)

private def tree_adv350B1Span8_10 : ChartTree 71 11 :=
  .split 0 true
    (.split 1 true
      (.split 1 false
        (.split 0 false
          (.split 2 false
            (.split 2 true
              (.split 0 true
                (.split 1 true
                  (.split 0 false
                    (.split 1 false
                      (.leaf leaf_adv350B1Span8_10_0)
                      (.leaf leaf_adv350B1Span8_10_1))
                    (.leaf leaf_adv350B1Span8_10_2))
                  (.leaf leaf_adv350B1Span8_10_3))
                (.leaf leaf_adv350B1Span8_10_4))
              (.leaf leaf_adv350B1Span8_10_5))
            (.leaf leaf_adv350B1Span8_10_6))
          (.leaf leaf_adv350B1Span8_10_7))
        (.split 0 false
          (.leaf leaf_adv350B1Span8_10_8)
          (.leaf leaf_adv350B1Span8_10_9)))
      (.leaf leaf_adv350B1Span8_10_10))
    (.leaf leaf_adv350B1Span8_10_11)

private theorem support_adv350B1Span8_10 : ∀ j, ((model_adv350B1Span8_10.support j).witness).Valid supportGridAdverse375BLowerB1Span8N64 (18/13:ℚ) := by
  decide +kernel

private theorem leaf_adv350B1Span8_10_0_valid : leaf_adv350B1Span8_10_0.Valid model_adv350B1Span8_10 (((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_10) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false) leaf_adv350B1Span8_10_0 (by decide +kernel)
private theorem leaf_adv350B1Span8_10_1_valid : leaf_adv350B1Span8_10_1.Valid model_adv350B1Span8_10 (((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_10) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_adv350B1Span8_10_1 (by decide +kernel)
private theorem leaf_adv350B1Span8_10_2_valid : leaf_adv350B1Span8_10_2.Valid model_adv350B1Span8_10 ((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_10) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true) leaf_adv350B1Span8_10_2 (by decide +kernel)
private theorem leaf_adv350B1Span8_10_3_valid : leaf_adv350B1Span8_10_3.Valid model_adv350B1Span8_10 (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_10) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true true) leaf_adv350B1Span8_10_3 (by decide +kernel)
private theorem leaf_adv350B1Span8_10_4_valid : leaf_adv350B1Span8_10_4.Valid model_adv350B1Span8_10 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_10) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 0 true true) leaf_adv350B1Span8_10_4 (by decide +kernel)
private theorem leaf_adv350B1Span8_10_5_valid : leaf_adv350B1Span8_10_5.Valid model_adv350B1Span8_10 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_10) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true true) leaf_adv350B1Span8_10_5 (by decide +kernel)
private theorem leaf_adv350B1Span8_10_6_valid : leaf_adv350B1Span8_10_6.Valid model_adv350B1Span8_10 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_10) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) leaf_adv350B1Span8_10_6 (by decide +kernel)
private theorem leaf_adv350B1Span8_10_7_valid : leaf_adv350B1Span8_10_7.Valid model_adv350B1Span8_10 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) leaf_adv350B1Span8_10_7 (by decide +kernel)
private theorem leaf_adv350B1Span8_10_8_valid : leaf_adv350B1Span8_10_8.Valid model_adv350B1Span8_10 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false) leaf_adv350B1Span8_10_8 (by decide +kernel)
private theorem leaf_adv350B1Span8_10_9_valid : leaf_adv350B1Span8_10_9.Valid model_adv350B1Span8_10 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true) leaf_adv350B1Span8_10_9 (by decide +kernel)
private theorem leaf_adv350B1Span8_10_10_valid : leaf_adv350B1Span8_10_10.Valid model_adv350B1Span8_10 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_10) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true) leaf_adv350B1Span8_10_10 (by decide +kernel)
private theorem leaf_adv350B1Span8_10_11_valid : leaf_adv350B1Span8_10_11.Valid model_adv350B1Span8_10 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_10) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_adv350B1Span8_10_11 (by decide +kernel)

private theorem valid_adv350B1Span8_10 : tree_adv350B1Span8_10.Valid model_adv350B1Span8_10 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv350B1Span8_10_0_valid,leaf_adv350B1Span8_10_1_valid⟩,leaf_adv350B1Span8_10_2_valid⟩,leaf_adv350B1Span8_10_3_valid⟩,leaf_adv350B1Span8_10_4_valid⟩,leaf_adv350B1Span8_10_5_valid⟩,leaf_adv350B1Span8_10_6_valid⟩,leaf_adv350B1Span8_10_7_valid⟩,⟨leaf_adv350B1Span8_10_8_valid,leaf_adv350B1Span8_10_9_valid⟩⟩,leaf_adv350B1Span8_10_10_valid⟩,leaf_adv350B1Span8_10_11_valid⟩

theorem middlePrimal_replay_adv350B1Span8_10 (p : ℝ) (hpa : (71/20 : ℝ)≤p) (hpb : p≤(18/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B1Span8_10.orders model_adv350B1Span8_10.signs := by
    simpa only [model_adv350B1Span8_10,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B1Span8_10.orders model_adv350B1Span8_10.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B1Span8_10.orders model_adv350B1Span8_10.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B1Span8_10.caps j).Valid (71/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B1Span8_10_0_valid
    · exact cap_adv350B1Span8_10_1_valid
    · exact cap_adv350B1Span8_10_2_valid
    · exact cap_adv350B1Span8_10_3_valid
    · exact cap_adv350B1Span8_10_4_valid
    · exact cap_adv350B1Span8_10_5_valid
    · exact cap_adv350B1Span8_10_6_valid
    · exact cap_adv350B1Span8_10_7_valid
    · exact cap_adv350B1Span8_10_8_valid
    · exact cap_adv350B1Span8_10_9_valid
    · exact cap_adv350B1Span8_10_10_valid
  have hExtra : model_adv350B1Span8_10.extra.eval (chartPoint p X)≤model_adv350B1Span8_10.extra.bound := by
    simp only [model_adv350B1Span8_10,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B1Span8_10.signs i (model_adv350B1Span8_10.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B1Span8_10 p (71/20 : ℝ) (18/5:ℚ) (18/13:ℚ) supportGridAdverse375BLowerB1Span8N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB1Span8N64,support_adv350B1Span8_10,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B1Span8_10 valid_adv350B1Span8_10
private def cap_adv350B1Span8_11_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(400000000543/400000000000:ℚ),(4669327/100000000:ℚ),(21561817/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_11_1_valid : cap_adv350B1Span8_11_1.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_11_1) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B1Span8_11 : ChartReplay 64 68 10 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,true,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB1Span8N64 (by decide) (18/13:ℚ) 191718981488996310943411024933684818589161138345254866483670536673857560491313741205322624008228704420881572427056427999620569022817143198381813877796293506533289337768028045428878376778413155486077622894525763923475327613349289321331668548047605583815448763899457433234052271516155395627627646294337549112670294013464914378648662280587003642475488551916168875323980391390979079600217896361756481387566460480651806655357673155570866792620309032908640974941182868963255113955054301938491231341071829946398603951379174240074537602074005160861488438741670877052416519971261146819148756256348382149955890783135957926745228981965914529315868263211182509441563882551705421114239398419450213608107313549156236496141544185073145131723451129184851421682719643043269873068097769363934883372275534837670743946055523375183163610492606011005967611943249267574412716005127832915507950971721455150938959894927195604677296871810069939192107166711858803281001432836033682020720376503735065399285172413807446898178653123744953064377246974195307213821520871535964855492696676560047959815745034013038334818291718154813699502051125157595379920017747183276015877814509101377342318030965187837957168463089589740222498102922831746957788006099021298581418986551886997455969359355685726415108430784909039766863033265766401112228430472232475325240833042191312189309945494426390081434393935329202855856780918283104756735703848752417030839703243282046056119258373491558524881859048252821092226343808438866290219871222800735208937620929148568960400755412620189490602485712975706321698552253526237046055043807839439515209107874500323912688679652621806712069955394896529908923032496890223419528031787015252409826910163756362301857577707755763818965977194018141904001312462491574041313236463462 j.val
  caps := ![cap_adv350B1Span8_10_0,cap_adv350B1Span8_11_1,cap_adv350B1Span8_10_2,cap_adv350B1Span8_10_3,cap_adv350B1Span8_10_4,cap_adv350B1Span8_10_1,cap_adv350B1Span8_10_6,cap_adv350B1Span8_10_7,cap_adv350B1Span8_10_8,cap_adv350B1Span8_10_9]
  extra := asRow 0 0

private def leaf_adv350B1Span8_11_0 : ReplayLeaf 68 10 := (decodeReplayLeaf 16 4120768584317825406225550515846292845339022856210156331347183199116880075954823247525159548698417546599320488258539814748385957828304635325872300152851464271282778815048068504823987572545521872858333446661027261713355040193614667950663758401077504 (-474616596178931103/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_11_1 : ReplayLeaf 68 10 := (decodeReplayLeaf 16 4106871113846203261921225572730856578256764045610419387482276028312233702531338584032429661338630390975404353227608987878581254749874944443913625008251245071226786289065028733971346454512115485770326744021613495745004674233206004399729230919860480 (-236507968144232871/50000000000000000:ℚ) true)
private def leaf_adv350B1Span8_11_2 : ReplayLeaf 68 10 := (decodeReplayLeaf 16 4120284840708264938160254171290444860659842192941978119499011259213574324712272775941749842229621501884804281461360727020116398021637894146267365651277903715536798662583089562689134672290461793130106323008797493114654786953020289883438819490963584 (-118640221198258443/25000000000000000:ℚ) true)
private def leaf_adv350B1Span8_11_3 : ReplayLeaf 68 10 := (decodeReplayLeaf 16 4006567428598815267173527003746701332122890643017578498711670406731033722899052849927659877118717836801430990121503027946501768101864621615532634389526300491734769906235253762991547823116263934955867691900255838551531032756872061599155809708769539 (-461463284829819219/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_11_4 : ReplayLeaf 68 10 := (decodeReplayLeaf 16 4087007932352458535837356038452828754244347055210810366032729923823169573728297699875055027947917622479160025872939628159476712039420069069962825319356771586903550929903717150574376864225487203549907803940257090499568122365213268078166738081607810 (-47072816010363027/10000000000000000:ℚ) true)
private def leaf_adv350B1Span8_11_5 : ReplayLeaf 68 10 := (decodeReplayLeaf 16 3739335367692141754538873222809695277463349208682020264180066558356739525461521339889350008776832450599882641890703893187440985912002417331830118562907946802381932760287158579324609771299446227659543625321990851694523811825444984492031617238401285 (-86136874961523231/20000000000000000:ℚ) true)
private def leaf_adv350B1Span8_11_6 : ReplayLeaf 68 10 := (decodeReplayLeaf 16 4063896594328097216298263674229667492953074233624422856464624870335518559958035049684560550461603461757265909067759061274167279668986010893940436469560953836194186435333493964916405189843207833585584428853336852943144703817962974698738453468774661 (-468066268466610183/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_11_7 : ReplayLeaf 68 10 := (decodeReplayLeaf 16 4114226610985885695823589427869940911094574521091144808466145921687073294181543436331686435573906692722751685633548313897311921604705938690806775814736221472409566002869994426612469563514840272598249682810912460523920457704359531695030700144185474 (-473863117143140067/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_11_8 : ReplayLeaf 68 10 := (decodeReplayLeaf 16 3830469803780242969865512499854105529070725656572225351347412080683891149844225395871900059206902776047590054491525629915126172339367541241273273092945860419573597037421362175493208978011049068680714310876082822524406445515540104911980960180961543 (-29481531326143689/6250000000000000:ℚ) true)
private def leaf_adv350B1Span8_11_9 : ReplayLeaf 68 10 := (decodeReplayLeaf 16 4041518894172940620468575095904089586543192473010307201180975638533130166394821137774324582909364662536587362129610509493190170176145607727913906005111326963595579576458085017585491197542524397732333021391293424870882481377632613654960425600463112 (-93097776128942642559/20000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_11_10 : ReplayLeaf 68 10 := (decodeReplayLeaf 16 4125664860431412304568413618448176255569333854301711686189952906798920907940026264469817024815557145284814484688038975722355051338893246944623546154719899352907697385253483369224742800003982319609084286459827897916105795004268336885011025835520130 (-59397567614049399/12500000000000000:ℚ) true)

private def tree_adv350B1Span8_11 : ChartTree 68 10 :=
  .split 0 true
    (.split 1 true
      (.split 0 false
        (.split 1 false
          (.split 2 false
            (.split 0 true
              (.split 1 true
                (.split 0 false
                  (.split 1 false
                    (.leaf leaf_adv350B1Span8_11_0)
                    (.leaf leaf_adv350B1Span8_11_1))
                  (.leaf leaf_adv350B1Span8_11_2))
                (.leaf leaf_adv350B1Span8_11_3))
              (.leaf leaf_adv350B1Span8_11_4))
            (.leaf leaf_adv350B1Span8_11_5))
          (.leaf leaf_adv350B1Span8_11_6))
        (.split 1 false
          (.leaf leaf_adv350B1Span8_11_7)
          (.leaf leaf_adv350B1Span8_11_8)))
      (.leaf leaf_adv350B1Span8_11_9))
    (.leaf leaf_adv350B1Span8_11_10)

private theorem support_adv350B1Span8_11 : ∀ j, ((model_adv350B1Span8_11.support j).witness).Valid supportGridAdverse375BLowerB1Span8N64 (18/13:ℚ) := by
  decide +kernel

private theorem leaf_adv350B1Span8_11_0_valid : leaf_adv350B1Span8_11_0.Valid model_adv350B1Span8_11 ((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_11) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false) leaf_adv350B1Span8_11_0 (by decide +kernel)
private theorem leaf_adv350B1Span8_11_1_valid : leaf_adv350B1Span8_11_1.Valid model_adv350B1Span8_11 ((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_11) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_adv350B1Span8_11_1 (by decide +kernel)
private theorem leaf_adv350B1Span8_11_2_valid : leaf_adv350B1Span8_11_2.Valid model_adv350B1Span8_11 (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_11) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true) leaf_adv350B1Span8_11_2 (by decide +kernel)
private theorem leaf_adv350B1Span8_11_3_valid : leaf_adv350B1Span8_11_3.Valid model_adv350B1Span8_11 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_11) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true) leaf_adv350B1Span8_11_3 (by decide +kernel)
private theorem leaf_adv350B1Span8_11_4_valid : leaf_adv350B1Span8_11_4.Valid model_adv350B1Span8_11 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_11) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_adv350B1Span8_11_4 (by decide +kernel)
private theorem leaf_adv350B1Span8_11_5_valid : leaf_adv350B1Span8_11_5.Valid model_adv350B1Span8_11 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_11) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) leaf_adv350B1Span8_11_5 (by decide +kernel)
private theorem leaf_adv350B1Span8_11_6_valid : leaf_adv350B1Span8_11_6.Valid model_adv350B1Span8_11 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_11) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_adv350B1Span8_11_6 (by decide +kernel)
private theorem leaf_adv350B1Span8_11_7_valid : leaf_adv350B1Span8_11_7.Valid model_adv350B1Span8_11 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_11) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false) leaf_adv350B1Span8_11_7 (by decide +kernel)
private theorem leaf_adv350B1Span8_11_8_valid : leaf_adv350B1Span8_11_8.Valid model_adv350B1Span8_11 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_11) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true) leaf_adv350B1Span8_11_8 (by decide +kernel)
private theorem leaf_adv350B1Span8_11_9_valid : leaf_adv350B1Span8_11_9.Valid model_adv350B1Span8_11 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_11) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true) leaf_adv350B1Span8_11_9 (by decide +kernel)
private theorem leaf_adv350B1Span8_11_10_valid : leaf_adv350B1Span8_11_10.Valid model_adv350B1Span8_11 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_11) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_adv350B1Span8_11_10 (by decide +kernel)

private theorem valid_adv350B1Span8_11 : tree_adv350B1Span8_11.Valid model_adv350B1Span8_11 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv350B1Span8_11_0_valid,leaf_adv350B1Span8_11_1_valid⟩,leaf_adv350B1Span8_11_2_valid⟩,leaf_adv350B1Span8_11_3_valid⟩,leaf_adv350B1Span8_11_4_valid⟩,leaf_adv350B1Span8_11_5_valid⟩,leaf_adv350B1Span8_11_6_valid⟩,⟨leaf_adv350B1Span8_11_7_valid,leaf_adv350B1Span8_11_8_valid⟩⟩,leaf_adv350B1Span8_11_9_valid⟩,leaf_adv350B1Span8_11_10_valid⟩

theorem middlePrimal_replay_adv350B1Span8_11 (p : ℝ) (hpa : (71/20 : ℝ)≤p) (hpb : p≤(18/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B1Span8_11.orders model_adv350B1Span8_11.signs := by
    simpa only [model_adv350B1Span8_11,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B1Span8_11.orders model_adv350B1Span8_11.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B1Span8_11.orders model_adv350B1Span8_11.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B1Span8_11.caps j).Valid (71/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B1Span8_10_0_valid
    · exact cap_adv350B1Span8_11_1_valid
    · exact cap_adv350B1Span8_10_2_valid
    · exact cap_adv350B1Span8_10_3_valid
    · exact cap_adv350B1Span8_10_4_valid
    · exact cap_adv350B1Span8_10_1_valid
    · exact cap_adv350B1Span8_10_6_valid
    · exact cap_adv350B1Span8_10_7_valid
    · exact cap_adv350B1Span8_10_8_valid
    · exact cap_adv350B1Span8_10_9_valid
  have hExtra : model_adv350B1Span8_11.extra.eval (chartPoint p X)≤model_adv350B1Span8_11.extra.bound := by
    simp only [model_adv350B1Span8_11,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B1Span8_11.signs i (model_adv350B1Span8_11.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B1Span8_11 p (71/20 : ℝ) (18/5:ℚ) (18/13:ℚ) supportGridAdverse375BLowerB1Span8N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB1Span8N64,support_adv350B1Span8_11,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B1Span8_11 valid_adv350B1Span8_11
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (71/20 : ℝ)≤p) (hb : p≤(18/5 : ℝ))
    (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 2 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![false,true,true]],![![true,true,true],![true,true,false],![false,false,true]]]
    OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B1Span8_10 p ha hb X h
  · exact middlePrimal_replay_adv350B1Span8_11 p ha hb X h

#print axioms solution
