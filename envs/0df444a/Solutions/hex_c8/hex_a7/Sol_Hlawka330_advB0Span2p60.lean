-- Prove2me | solution 1 for Hlawka330.advB0Span2p60
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:14:54.684408+00:00
-- url     : https://prove2.me/submissions/2983a351-474d-4fbc-88c2-d0917420c7ea

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower330B0Span2N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10223477649556, 10223477649559), (10448423173084, 10448423173087), (10674823751849, 10674823751852),
  (10902666869347, 10902666869350), (11131940299822, 11131940299825), (11362632097386, 11362632097389), (11594730585690, 11594730585693),
  (11828224348120, 11828224348123), (12063102218483, 12063102218486), (12299353272145, 12299353272148), (12536966817608, 12536966817611),
  (12775932388473, 12775932388476), (13016239735805, 13016239735808), (13257878820831, 13257878820834), (13500839807988, 13500839807991),
  (13745113058283, 13745113058286), (13990689122948, 13990689122951), (14237558737375, 14237558737378), (14485712815324, 14485712815327),
  (14735142443371, 14735142443374), (14985838875600, 14985838875603), (15237793528514, 15237793528517), (15490997976162, 15490997976165),
  (15745443945467, 15745443945470), (16001123311737, 16001123311740), (16258028094367, 16258028094370), (16516150452704, 16516150452707),
  (16775482682082, 16775482682085), (17036017210001, 17036017210004), (17297746592466, 17297746592469), (17560663510457, 17560663510460),
  (17824760766533, 17824760766536), (18090031281565, 18090031281568), (18356468091590, 18356468091593), (18624064344776, 18624064344779),
  (18892813298502, 18892813298505), (19162708316539, 19162708316542), (19433742866335, 19433742866338), (19705910516385, 19705910516388),
  (19979204933711, 19979204933714), (20253619881407, 20253619881410), (20529149216286, 20529149216289), (20805786886596, 20805786886599),
  (21083526929815, 21083526929818), (21362363470522, 21362363470525), (21642290718334, 21642290718337), (21923302965910, 21923302965913),
  (22205394587026, 22205394587029), (22488560034703, 22488560034706), (22772793839397, 22772793839400), (23058090607252, 23058090607255),
  (23344445018396, 23344445018399), (23631851825303, 23631851825306), (23920305851190, 23920305851193), (24209801988478, 24209801988481),
  (24500335197289, 24500335197292), (24791900503988, 24791900503991), (25084492999777, 25084492999780), (25378107839321, 25378107839324),
  (25672740239415, 25672740239418), (25968385477698, 25968385477701), (26265038891391, 26265038891394), (26562695876083, 26562695876086),
  (26861351884541, 26861351884544)
]

def supportGridAdverse375BLower330B0Span2N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLower330B0Span2N64[i.val]!⟩

theorem supportGridValidAdverse375BLower330B0Span2N64 : supportGridAdverse375BLower330B0Span2N64.Valid (67/47:ℚ) (67/47:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (33/10 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2337330834347/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (806462920343/5000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12337330834347/10000000000000 : ℝ) ^ (33/10 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12337330834347/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(33/10:ℚ)) ⟨12337330834347, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13950256675033/10000000000000 : ℝ) ^ (33/10 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13950256675033/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(33/10:ℚ)) ⟨13950256675033, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (33/10 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(119913/100000:ℚ),(444903/200000:ℚ),(22401/31250:ℚ),(2337330834347/10000000000000:ℚ),(806462920343/5000000000000:ℚ)⟩
private def cap_adv330B0Span2p60_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5947413/100000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p60_0_0_valid : cap_adv330B0Span2p60_0_0.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p60_0_0) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p60_0_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(10199801/25000000:ℚ),(5576667/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p60_0_1_valid : cap_adv330B0Span2p60_0_1.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p60_0_1) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p60_0_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1336178964321/2000000000000:ℚ),(9738273/25000000:ℚ),(9738273/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p60_0_2_valid : cap_adv330B0Span2p60_0_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p60_0_2) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p60_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p60_0_3_valid : cap_adv330B0Span2p60_0_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p60_0_3) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p60_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(5947413/100000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p60_0_4_valid : cap_adv330B0Span2p60_0_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p60_0_4) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p60_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(451176301351/625000000000:ℚ),(7048643/25000000:ℚ),(9738273/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p60_0_5_valid : cap_adv330B0Span2p60_0_5.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p60_0_5) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(967480405287/2500000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(967480405287/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p60_0_6 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(46536669259/80000000000:ℚ),(49711611/100000000:ℚ),(34712277/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p60_0_6_valid : cap_adv330B0Span2p60_0_6.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p60_0_6) (p:=(33/10:ℚ)) (caps:=![⟨(967480405287/2500000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(967480405287/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p60_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(22264879/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p60_0_7_valid : cap_adv330B0Span2p60_0_7.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p60_0_7) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p60_0 : ChartReplay 64 31 8 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 6430077467765791795846807602925609956562918473692762559650547232449672131967632740872667352635493727768973246746562212837237746960702382638518636676126417416222148366948913197806654505967759174693339910912533231942928020387357450367422080580066598243743322739945365326146510708722218271444150257122902296413130087959416967945110247535069629465889805578811695695083023671897049723048835783362034783223194604589467514605609719320378310825974372412786324957694473681470389151176984084592663082403544429692969024311355940392147258531366249346663203753568318416184499894561648857047037133152337832027056050517332790933560685321450130156522464155155449988127697306895406808577531540239880459202420419283312605127156011362634133692814335185011372291829549823108429767995511006634722618280613396968825374589097 j.val
  caps := ![cap_adv330B0Span2p60_0_0,cap_adv330B0Span2p60_0_1,cap_adv330B0Span2p60_0_2,cap_adv330B0Span2p60_0_3,cap_adv330B0Span2p60_0_4,cap_adv330B0Span2p60_0_5,cap_adv330B0Span2p60_0_6,cap_adv330B0Span2p60_0_7]
  extra := asRow 0 0

private def leaf_adv330B0Span2p60_0_0 : ReplayLeaf 31 8 := (decodeReplayLeaf 16 3498575376177865164826544604483666754140650725157920609507315874298958406791423523467136059089266091902711209968641891899067886399898544694278092359826559036832714900274118196724127743016147211262844712276748561074309806759681703318370537125441665 (-20147721441636573/5000000000000000:ℚ) true)
private def leaf_adv330B0Span2p60_0_1 : ReplayLeaf 31 8 := (decodeReplayLeaf 16 3437676139893059179952686287727687837650542136119590321202607112267967113700884572020194774768889811233543343953218578264272005786003068786108877362286393155208906405020361929039605950237865561881080819654092968950302759324173442300380058964512898 (-1285433306573244483/312500000000000000:ℚ) true)
private def leaf_adv330B0Span2p60_0_2 : ReplayLeaf 31 8 := (decodeReplayLeaf 16 3479166843871330186520699286582270146496254516561825401659482932704054084033152152172763539109025035604515035146587789101933123006918846874283531908409795585930663104111406260884559564621464441088430184169750429739511845985377932938429835666018433 (-125224693982121866667/31250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p60_0_3 : ReplayLeaf 31 8 := (decodeReplayLeaf 16 3412913660841687170693946763170761106050752719858032170784425263407270808915147349694960514045033514063273880530976447554103736872338231616417897585811537079782652404009640598641671217636553690214011889259354787730933331075245342414943552428802178 (-30710015412480323829/7812500000000000000:ℚ) true)
private def leaf_adv330B0Span2p60_0_4 : ReplayLeaf 31 8 := (decodeReplayLeaf 16 2409628138313925059945331377714239522231119179446187562900438932821519468770665583096952588149209247317295238363634448778143827605137435076778511589003881434141009028884215211533813132800590887332677721815929491702698987281444517297374042185535617 (-1020118075189733201073/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p60_0_5 : ReplayLeaf 31 8 := (decodeReplayLeaf 16 2780699182370118563481682796911500820378310303739780310563726770015006144595256587827633708241380518329248038344369380679863375683798335294827391403789165981390046385403212868380118559725393550708726677362975178643472508654857260344192951582826625 (-406709707680548872767/100000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p60_0_6 : ReplayLeaf 31 8 := (decodeReplayLeaf 16 2520295663134410765948679134470306026756839561092313493384473475123803792878948272033632462540971467709653528570307557561211975111210266761192054302317756893122566954870556401659776311286619842808577142593412422638089648799049413379113650737557634 (-52188295095218223/12500000000000000:ℚ) true)
private def leaf_adv330B0Span2p60_0_7 : ReplayLeaf 31 8 := (decodeReplayLeaf 16 2091749408204694812166352024831134988381380219189095879238736861388010017972696505440364894207360318393103395640297677816453817153131446614610474860234502271539138184343246807420880313984057621420726059638865994598061952521750234133594279893926017 (-994515566461232793633/250000000000000000000:ℚ) true)

private def tree_adv330B0Span2p60_0 : ChartTree 31 8 :=
  .split 2 false
    (.leaf leaf_adv330B0Span2p60_0_0)
    (.split 2 true
      (.leaf leaf_adv330B0Span2p60_0_1)
      (.split 1 false
        (.leaf leaf_adv330B0Span2p60_0_2)
        (.split 1 true
          (.leaf leaf_adv330B0Span2p60_0_3)
          (.split 0 true
            (.split 0 false
              (.leaf leaf_adv330B0Span2p60_0_4)
              (.split 2 false
                (.leaf leaf_adv330B0Span2p60_0_5)
                (.leaf leaf_adv330B0Span2p60_0_6)))
            (.leaf leaf_adv330B0Span2p60_0_7)))))

private theorem support_adv330B0Span2p60_0 : ∀ j, ((model_adv330B0Span2p60_0.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p60_0_0_valid : leaf_adv330B0Span2p60_0_0.Valid model_adv330B0Span2p60_0 ((tailRatioRanges (1:ℚ)).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p60_0) (R:=(tailRatioRanges (1:ℚ)).bisect 2 false false) leaf_adv330B0Span2p60_0_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p60_0_1_valid : leaf_adv330B0Span2p60_0_1.Valid model_adv330B0Span2p60_0 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p60_0) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false) leaf_adv330B0Span2p60_0_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p60_0_2_valid : leaf_adv330B0Span2p60_0_2.Valid model_adv330B0Span2p60_0 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p60_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false false) leaf_adv330B0Span2p60_0_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p60_0_3_valid : leaf_adv330B0Span2p60_0_3.Valid model_adv330B0Span2p60_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p60_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true false) leaf_adv330B0Span2p60_0_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p60_0_4_valid : leaf_adv330B0Span2p60_0_4.Valid model_adv330B0Span2p60_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p60_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false false) leaf_adv330B0Span2p60_0_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p60_0_5_valid : leaf_adv330B0Span2p60_0_5.Valid model_adv330B0Span2p60_0 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p60_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 false false) leaf_adv330B0Span2p60_0_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p60_0_6_valid : leaf_adv330B0Span2p60_0_6.Valid model_adv330B0Span2p60_0 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p60_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 false true) leaf_adv330B0Span2p60_0_6 (by decide +kernel)
private theorem leaf_adv330B0Span2p60_0_7_valid : leaf_adv330B0Span2p60_0_7.Valid model_adv330B0Span2p60_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p60_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 true true) leaf_adv330B0Span2p60_0_7 (by decide +kernel)

private theorem valid_adv330B0Span2p60_0 : tree_adv330B0Span2p60_0.Valid model_adv330B0Span2p60_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_adv330B0Span2p60_0_0_valid,⟨leaf_adv330B0Span2p60_0_1_valid,⟨leaf_adv330B0Span2p60_0_2_valid,⟨leaf_adv330B0Span2p60_0_3_valid,⟨⟨leaf_adv330B0Span2p60_0_4_valid,⟨leaf_adv330B0Span2p60_0_5_valid,leaf_adv330B0Span2p60_0_6_valid⟩⟩,leaf_adv330B0Span2p60_0_7_valid⟩⟩⟩⟩⟩

theorem middlePrimal_replay_adv330B0Span2p60_0 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p60_0.orders model_adv330B0Span2p60_0.signs := by
    simpa only [model_adv330B0Span2p60_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p60_0.orders model_adv330B0Span2p60_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p60_0.orders model_adv330B0Span2p60_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p60_0.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p60_0_0_valid
    · exact cap_adv330B0Span2p60_0_1_valid
    · exact cap_adv330B0Span2p60_0_2_valid
    · exact cap_adv330B0Span2p60_0_3_valid
    · exact cap_adv330B0Span2p60_0_4_valid
    · exact cap_adv330B0Span2p60_0_5_valid
    · exact cap_adv330B0Span2p60_0_6_valid
    · exact cap_adv330B0Span2p60_0_7_valid
  have hExtra : model_adv330B0Span2p60_0.extra.eval (chartPoint p X)≤model_adv330B0Span2p60_0.extra.bound := by
    simp only [model_adv330B0Span2p60_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p60_0.signs i (model_adv330B0Span2p60_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p60_0 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p60_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p60_0 valid_adv330B0Span2p60_0

private def model_adv330B0Span2p60_1 : ChartReplay 64 5 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 1608005346393373420436449686695914750555679744867886089867141111563822324633546962812201582667774722735180472805664726635571224220 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p60_1_0 : ReplayLeaf 5 0 := (decodeReplayLeaf 16 3463866381487940403064779350898103276070196378096413957918435270377323775208248123190755393158004588767748130340058584954760219006102945953349201147880238698382888429646987206342105101503213571376454910827712704342086908929724365323049834054811682 (-997391906610053882907/250000000000000000000:ℚ) true)

private def tree_adv330B0Span2p60_1 : ChartTree 5 0 :=
  .leaf leaf_adv330B0Span2p60_1_0

private theorem support_adv330B0Span2p60_1 : ∀ j, ((model_adv330B0Span2p60_1.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p60_1_0_valid : leaf_adv330B0Span2p60_1_0.Valid model_adv330B0Span2p60_1 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p60_1) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p60_1_0 (by decide +kernel)

private theorem valid_adv330B0Span2p60_1 : tree_adv330B0Span2p60_1.Valid model_adv330B0Span2p60_1 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p60_1_0_valid

theorem middlePrimal_replay_adv330B0Span2p60_1 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p60_1.orders model_adv330B0Span2p60_1.signs := by
    simpa only [model_adv330B0Span2p60_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p60_1.orders model_adv330B0Span2p60_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p60_1.orders model_adv330B0Span2p60_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p60_1.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p60_1.extra.eval (chartPoint p X)≤model_adv330B0Span2p60_1.extra.bound := by
    simp only [model_adv330B0Span2p60_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p60_1.signs i (model_adv330B0Span2p60_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p60_1 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p60_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p60_1 valid_adv330B0Span2p60_1

private def model_adv330B0Span2p60_2 : ChartReplay 64 5 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 1589557288524520795963956785433374907617462394402831298843762421521878253295916288721191337295739818119417427110042480405631377052 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p60_2_0 : ReplayLeaf 5 0 := (decodeReplayLeaf 16 3444557713116311010128235059931455557100295382786177890126827609107418230642750933101643946041774707887045457748628282124935372905781350152963780932355673258285983034981450378974142200101751868724677060230060978501855233865960121855063827877793826 (-991832145905902721337/250000000000000000000:ℚ) true)

private def tree_adv330B0Span2p60_2 : ChartTree 5 0 :=
  .leaf leaf_adv330B0Span2p60_2_0

private theorem support_adv330B0Span2p60_2 : ∀ j, ((model_adv330B0Span2p60_2.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p60_2_0_valid : leaf_adv330B0Span2p60_2_0.Valid model_adv330B0Span2p60_2 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p60_2) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p60_2_0 (by decide +kernel)

private theorem valid_adv330B0Span2p60_2 : tree_adv330B0Span2p60_2.Valid model_adv330B0Span2p60_2 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p60_2_0_valid

theorem middlePrimal_replay_adv330B0Span2p60_2 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p60_2.orders model_adv330B0Span2p60_2.signs := by
    simpa only [model_adv330B0Span2p60_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p60_2.orders model_adv330B0Span2p60_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p60_2.orders model_adv330B0Span2p60_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p60_2.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p60_2.extra.eval (chartPoint p X)≤model_adv330B0Span2p60_2.extra.bound := by
    simp only [model_adv330B0Span2p60_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p60_2.signs i (model_adv330B0Span2p60_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p60_2 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p60_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p60_2 valid_adv330B0Span2p60_2

private def model_adv330B0Span2p60_3 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![false,false,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p60_3_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 2094407653833453132948244311023593814433491063443905027546816817949855426058211527342898888107482951240273667655691350333323093620306736608513699986422472881675121062369132376439581464088711791841923020626815881104984833490962328463337981843513344 (-14585977066266779841/3906250000000000000:ℚ) true)

private def tree_adv330B0Span2p60_3 : ChartTree 0 0 :=
  .leaf leaf_adv330B0Span2p60_3_0

private theorem support_adv330B0Span2p60_3 : ∀ j, ((model_adv330B0Span2p60_3.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p60_3_0_valid : leaf_adv330B0Span2p60_3_0.Valid model_adv330B0Span2p60_3 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p60_3) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p60_3_0 (by decide +kernel)

private theorem valid_adv330B0Span2p60_3 : tree_adv330B0Span2p60_3.Valid model_adv330B0Span2p60_3 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p60_3_0_valid

theorem middlePrimal_replay_adv330B0Span2p60_3 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![false,false,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p60_3.orders model_adv330B0Span2p60_3.signs := by
    simpa only [model_adv330B0Span2p60_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p60_3.orders model_adv330B0Span2p60_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p60_3.orders model_adv330B0Span2p60_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p60_3.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p60_3.extra.eval (chartPoint p X)≤model_adv330B0Span2p60_3.extra.bound := by
    simp only [model_adv330B0Span2p60_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p60_3.signs i (model_adv330B0Span2p60_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p60_3 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p60_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p60_3 valid_adv330B0Span2p60_3

private def model_adv330B0Span2p60_4 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![false,false,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p60_4_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 15 306388241293026599888445383683679295483713072436183147935094881746958781984720081757200149110548981880150666216672096591118690595087421934272405814141972818271373736920042952476347101584805543628344130218430443989227788806404075520 (-1760633841159126119109/500000000000000000000:ℚ) true)

private def tree_adv330B0Span2p60_4 : ChartTree 0 0 :=
  .leaf leaf_adv330B0Span2p60_4_0

private theorem support_adv330B0Span2p60_4 : ∀ j, ((model_adv330B0Span2p60_4.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p60_4_0_valid : leaf_adv330B0Span2p60_4_0.Valid model_adv330B0Span2p60_4 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p60_4) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p60_4_0 (by decide +kernel)

private theorem valid_adv330B0Span2p60_4 : tree_adv330B0Span2p60_4.Valid model_adv330B0Span2p60_4 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p60_4_0_valid

theorem middlePrimal_replay_adv330B0Span2p60_4 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![false,false,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p60_4.orders model_adv330B0Span2p60_4.signs := by
    simpa only [model_adv330B0Span2p60_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p60_4.orders model_adv330B0Span2p60_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p60_4.orders model_adv330B0Span2p60_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p60_4.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p60_4.extra.eval (chartPoint p X)≤model_adv330B0Span2p60_4.extra.bound := by
    simp only [model_adv330B0Span2p60_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p60_4.signs i (model_adv330B0Span2p60_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p60_4 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p60_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p60_4 valid_adv330B0Span2p60_4

private def model_adv330B0Span2p60_5 : ChartReplay 64 1 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![false,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 31132911309546403228903356 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p60_5_0 : ReplayLeaf 1 0 := (decodeReplayLeaf 12 14507026889862533740911600550174248012939860227660544119722101775009805237338292108699605100192545426930905637634929795840691963913563103335889156429920264326213897324429291494862422016 (-1033899408370619376123/250000000000000000000:ℚ) true)

private def tree_adv330B0Span2p60_5 : ChartTree 1 0 :=
  .leaf leaf_adv330B0Span2p60_5_0

private theorem support_adv330B0Span2p60_5 : ∀ j, ((model_adv330B0Span2p60_5.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p60_5_0_valid : leaf_adv330B0Span2p60_5_0.Valid model_adv330B0Span2p60_5 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p60_5) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p60_5_0 (by decide +kernel)

private theorem valid_adv330B0Span2p60_5 : tree_adv330B0Span2p60_5.Valid model_adv330B0Span2p60_5 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p60_5_0_valid

theorem middlePrimal_replay_adv330B0Span2p60_5 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![false,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p60_5.orders model_adv330B0Span2p60_5.signs := by
    simpa only [model_adv330B0Span2p60_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p60_5.orders model_adv330B0Span2p60_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p60_5.orders model_adv330B0Span2p60_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p60_5.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p60_5.extra.eval (chartPoint p X)≤model_adv330B0Span2p60_5.extra.bound := by
    simp only [model_adv330B0Span2p60_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p60_5.signs i (model_adv330B0Span2p60_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p60_5 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p60_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p60_5 valid_adv330B0Span2p60_5

private def model_adv330B0Span2p60_6 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,false,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p60_6_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 15 489939407613456345590920803461943682567523828219669322864488216099458131865560430298357372639949237670600834098193243040246525118673060580087834133869931612892915657361194421211683195880943095413991122196026877065419660643506098176 (-2067358768674874243767/500000000000000000000:ℚ) true)

private def tree_adv330B0Span2p60_6 : ChartTree 0 0 :=
  .leaf leaf_adv330B0Span2p60_6_0

private theorem support_adv330B0Span2p60_6 : ∀ j, ((model_adv330B0Span2p60_6.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p60_6_0_valid : leaf_adv330B0Span2p60_6_0.Valid model_adv330B0Span2p60_6 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p60_6) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p60_6_0 (by decide +kernel)

private theorem valid_adv330B0Span2p60_6 : tree_adv330B0Span2p60_6.Valid model_adv330B0Span2p60_6 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p60_6_0_valid

theorem middlePrimal_replay_adv330B0Span2p60_6 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,false,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p60_6.orders model_adv330B0Span2p60_6.signs := by
    simpa only [model_adv330B0Span2p60_6,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p60_6.orders model_adv330B0Span2p60_6.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p60_6.orders model_adv330B0Span2p60_6.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p60_6.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p60_6.extra.eval (chartPoint p X)≤model_adv330B0Span2p60_6.extra.bound := by
    simp only [model_adv330B0Span2p60_6,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p60_6.signs i (model_adv330B0Span2p60_6.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p60_6 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p60_6,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p60_6 valid_adv330B0Span2p60_6

private def model_adv330B0Span2p60_7 : ChartReplay 64 6 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 96934294638373152426301329228854450592404318678445180568436008553667548730876429086777675116103963030051829302755795253956628352517926487502169672839793764 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p60_7_0 : ReplayLeaf 6 0 := (decodeReplayLeaf 16 787491593599092498720678405649819312591935356302244123560714676521917583529782931536121759553223642846599404720150413777672251288857906472052894648688440945064014279411715440294562574612113912405575141774828285204835207038259813709873734960152576 (-415861779567295200147/100000000000000000000:ℚ) true)

private def tree_adv330B0Span2p60_7 : ChartTree 6 0 :=
  .leaf leaf_adv330B0Span2p60_7_0

private theorem support_adv330B0Span2p60_7 : ∀ j, ((model_adv330B0Span2p60_7.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p60_7_0_valid : leaf_adv330B0Span2p60_7_0.Valid model_adv330B0Span2p60_7 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p60_7) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p60_7_0 (by decide +kernel)

private theorem valid_adv330B0Span2p60_7 : tree_adv330B0Span2p60_7.Valid model_adv330B0Span2p60_7 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p60_7_0_valid

theorem middlePrimal_replay_adv330B0Span2p60_7 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p60_7.orders model_adv330B0Span2p60_7.signs := by
    simpa only [model_adv330B0Span2p60_7,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p60_7.orders model_adv330B0Span2p60_7.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p60_7.orders model_adv330B0Span2p60_7.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p60_7.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p60_7.extra.eval (chartPoint p X)≤model_adv330B0Span2p60_7.extra.bound := by
    simp only [model_adv330B0Span2p60_7,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p60_7.signs i (model_adv330B0Span2p60_7.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p60_7 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p60_7,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p60_7 valid_adv330B0Span2p60_7

private def model_adv330B0Span2p60_8 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,false,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p60_8_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 12 3549228144795290379389662197373679973368460108235618969510977801679707557812900325456753129943798483965676270227361354493888073880188118486096317638058262016850924395762953027644203008 (-1772575327220217429/500000000000000000:ℚ) true)

private def tree_adv330B0Span2p60_8 : ChartTree 0 0 :=
  .leaf leaf_adv330B0Span2p60_8_0

private theorem support_adv330B0Span2p60_8 : ∀ j, ((model_adv330B0Span2p60_8.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p60_8_0_valid : leaf_adv330B0Span2p60_8_0.Valid model_adv330B0Span2p60_8 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p60_8) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p60_8_0 (by decide +kernel)

private theorem valid_adv330B0Span2p60_8 : tree_adv330B0Span2p60_8.Valid model_adv330B0Span2p60_8 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p60_8_0_valid

theorem middlePrimal_replay_adv330B0Span2p60_8 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,false,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p60_8.orders model_adv330B0Span2p60_8.signs := by
    simpa only [model_adv330B0Span2p60_8,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p60_8.orders model_adv330B0Span2p60_8.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p60_8.orders model_adv330B0Span2p60_8.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p60_8.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p60_8.extra.eval (chartPoint p X)≤model_adv330B0Span2p60_8.extra.bound := by
    simp only [model_adv330B0Span2p60_8,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p60_8.signs i (model_adv330B0Span2p60_8.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p60_8 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p60_8,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p60_8 valid_adv330B0Span2p60_8

private def model_adv330B0Span2p60_9 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p60_9_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 13 29491611312583478308571666300036393116238585789168463794671012362309252150238386657056918770713213008740890682861516516333596223079948855783240494879465941863221262428635389771931011448556715265888256 (-78249757569351/20000000000000:ℚ) true)

private def tree_adv330B0Span2p60_9 : ChartTree 0 0 :=
  .leaf leaf_adv330B0Span2p60_9_0

private theorem support_adv330B0Span2p60_9 : ∀ j, ((model_adv330B0Span2p60_9.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p60_9_0_valid : leaf_adv330B0Span2p60_9_0.Valid model_adv330B0Span2p60_9 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p60_9) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p60_9_0 (by decide +kernel)

private theorem valid_adv330B0Span2p60_9 : tree_adv330B0Span2p60_9.Valid model_adv330B0Span2p60_9 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p60_9_0_valid

theorem middlePrimal_replay_adv330B0Span2p60_9 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p60_9.orders model_adv330B0Span2p60_9.signs := by
    simpa only [model_adv330B0Span2p60_9,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p60_9.orders model_adv330B0Span2p60_9.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p60_9.orders model_adv330B0Span2p60_9.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p60_9.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p60_9.extra.eval (chartPoint p X)≤model_adv330B0Span2p60_9.extra.bound := by
    simp only [model_adv330B0Span2p60_9,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p60_9.signs i (model_adv330B0Span2p60_9.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p60_9 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p60_9,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p60_9 valid_adv330B0Span2p60_9

private def model_adv330B0Span2p60_10 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,false,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 2219853204568365426397838614459027979507258182604464 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p60_10_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 748967428398119894393568170139652369719547681218701496346439103074019857299201735277938359696510492019260101321335554725375842710336861283435799421438416565284557143890124136317939232559365656718296016088160816887938308152887332898 (-242810478352938570399/62500000000000000000:ℚ) true)

private def tree_adv330B0Span2p60_10 : ChartTree 2 0 :=
  .leaf leaf_adv330B0Span2p60_10_0

private theorem support_adv330B0Span2p60_10 : ∀ j, ((model_adv330B0Span2p60_10.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p60_10_0_valid : leaf_adv330B0Span2p60_10_0.Valid model_adv330B0Span2p60_10 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p60_10) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p60_10_0 (by decide +kernel)

private theorem valid_adv330B0Span2p60_10 : tree_adv330B0Span2p60_10.Valid model_adv330B0Span2p60_10 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p60_10_0_valid

theorem middlePrimal_replay_adv330B0Span2p60_10 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,false,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p60_10.orders model_adv330B0Span2p60_10.signs := by
    simpa only [model_adv330B0Span2p60_10,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p60_10.orders model_adv330B0Span2p60_10.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p60_10.orders model_adv330B0Span2p60_10.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p60_10.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p60_10.extra.eval (chartPoint p X)≤model_adv330B0Span2p60_10.extra.bound := by
    simp only [model_adv330B0Span2p60_10,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p60_10.signs i (model_adv330B0Span2p60_10.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p60_10 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p60_10,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p60_10 valid_adv330B0Span2p60_10

private def model_adv330B0Span2p60_11 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,false,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 2219853204568365426397838614459027979507258182604464 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p60_11_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 728609976595827147405475955248640687465250335974040791493505563170792072872678207376734674260466290067164268129533769244921038097751024168769375788685023949529428667174186261927936357493154201297044464432805567833111807095601000482 (-944842884561229488369/250000000000000000000:ℚ) true)

private def tree_adv330B0Span2p60_11 : ChartTree 2 0 :=
  .leaf leaf_adv330B0Span2p60_11_0

private theorem support_adv330B0Span2p60_11 : ∀ j, ((model_adv330B0Span2p60_11.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p60_11_0_valid : leaf_adv330B0Span2p60_11_0.Valid model_adv330B0Span2p60_11 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p60_11) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p60_11_0 (by decide +kernel)

private theorem valid_adv330B0Span2p60_11 : tree_adv330B0Span2p60_11.Valid model_adv330B0Span2p60_11 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p60_11_0_valid

theorem middlePrimal_replay_adv330B0Span2p60_11 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,false,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p60_11.orders model_adv330B0Span2p60_11.signs := by
    simpa only [model_adv330B0Span2p60_11,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p60_11.orders model_adv330B0Span2p60_11.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p60_11.orders model_adv330B0Span2p60_11.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p60_11.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p60_11.extra.eval (chartPoint p X)≤model_adv330B0Span2p60_11.extra.bound := by
    simp only [model_adv330B0Span2p60_11,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p60_11.signs i (model_adv330B0Span2p60_11.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p60_11 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p60_11,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p60_11 valid_adv330B0Span2p60_11

private def model_adv330B0Span2p60_12 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 224126362175544549727334090557659093247224078359412245016271507838653072294504 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p60_12_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 2399766822187910568759690358893168422598479384516147343280053256163287733132686512929634018851930151870028746388997417224418338851450374411537738062532179305348340959414807691487875649310659307065687697881570468448125193462272669190352530418741248 (-130502419853842270089/31250000000000000000:ℚ) true)

private def tree_adv330B0Span2p60_12 : ChartTree 3 0 :=
  .leaf leaf_adv330B0Span2p60_12_0

private theorem support_adv330B0Span2p60_12 : ∀ j, ((model_adv330B0Span2p60_12.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p60_12_0_valid : leaf_adv330B0Span2p60_12_0.Valid model_adv330B0Span2p60_12 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p60_12) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p60_12_0 (by decide +kernel)

private theorem valid_adv330B0Span2p60_12 : tree_adv330B0Span2p60_12.Valid model_adv330B0Span2p60_12 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p60_12_0_valid

theorem middlePrimal_replay_adv330B0Span2p60_12 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p60_12.orders model_adv330B0Span2p60_12.signs := by
    simpa only [model_adv330B0Span2p60_12,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p60_12.orders model_adv330B0Span2p60_12.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p60_12.orders model_adv330B0Span2p60_12.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p60_12.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p60_12.extra.eval (chartPoint p X)≤model_adv330B0Span2p60_12.extra.bound := by
    simp only [model_adv330B0Span2p60_12,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p60_12.signs i (model_adv330B0Span2p60_12.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p60_12 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p60_12,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p60_12 valid_adv330B0Span2p60_12

private def model_adv330B0Span2p60_13 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 932575180127253949123918449125824422347057437890172 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p60_13_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 14 138525645613170621078406729227222955112905891270905102285006614346112242707064143289592132747110932913907349541044679928832197828789048039973457565883062301081146881511710014501230255560012169669872224258725768171520 (-255583845717263913/62500000000000000:ℚ) true)

private def tree_adv330B0Span2p60_13 : ChartTree 2 0 :=
  .leaf leaf_adv330B0Span2p60_13_0

private theorem support_adv330B0Span2p60_13 : ∀ j, ((model_adv330B0Span2p60_13.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p60_13_0_valid : leaf_adv330B0Span2p60_13_0.Valid model_adv330B0Span2p60_13 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p60_13) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p60_13_0 (by decide +kernel)

private theorem valid_adv330B0Span2p60_13 : tree_adv330B0Span2p60_13.Valid model_adv330B0Span2p60_13 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p60_13_0_valid

theorem middlePrimal_replay_adv330B0Span2p60_13 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p60_13.orders model_adv330B0Span2p60_13.signs := by
    simpa only [model_adv330B0Span2p60_13,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p60_13.orders model_adv330B0Span2p60_13.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p60_13.orders model_adv330B0Span2p60_13.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p60_13.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p60_13.extra.eval (chartPoint p X)≤model_adv330B0Span2p60_13.extra.bound := by
    simp only [model_adv330B0Span2p60_13,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p60_13.signs i (model_adv330B0Span2p60_13.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p60_13 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p60_13,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p60_13 valid_adv330B0Span2p60_13

private def model_adv330B0Span2p60_14 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![false,false,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 2230074522900035295262372187148626072517597009861056 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p60_14_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 16 3062065298026123166568154203255781959400305159351816477514191700081101561360206783593825673403086040735921843785181083177743338057768172912642873618540205050189762785489167528106609367150768416992956981797621619334113529710214169339625657987305506 (-2000851351789531617663/500000000000000000000:ℚ) true)

private def tree_adv330B0Span2p60_14 : ChartTree 2 0 :=
  .leaf leaf_adv330B0Span2p60_14_0

private theorem support_adv330B0Span2p60_14 : ∀ j, ((model_adv330B0Span2p60_14.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p60_14_0_valid : leaf_adv330B0Span2p60_14_0.Valid model_adv330B0Span2p60_14 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p60_14) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p60_14_0 (by decide +kernel)

private theorem valid_adv330B0Span2p60_14 : tree_adv330B0Span2p60_14.Valid model_adv330B0Span2p60_14 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p60_14_0_valid

theorem middlePrimal_replay_adv330B0Span2p60_14 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,false,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p60_14.orders model_adv330B0Span2p60_14.signs := by
    simpa only [model_adv330B0Span2p60_14,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p60_14.orders model_adv330B0Span2p60_14.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p60_14.orders model_adv330B0Span2p60_14.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p60_14.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p60_14.extra.eval (chartPoint p X)≤model_adv330B0Span2p60_14.extra.bound := by
    simp only [model_adv330B0Span2p60_14,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p60_14.signs i (model_adv330B0Span2p60_14.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p60_14 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p60_14,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p60_14 valid_adv330B0Span2p60_14

private def model_adv330B0Span2p60_15 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![false,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 135445218599357497942684399536335086431842703452944678461113055298500028258164 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p60_15_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 2539304375044286082457080821392924550478442499277589953803126264774433407481246980901213713376014146084190578981871460868545555444696523579099408437993612676390482395359997453953743293673426614682436120735000159599466073488473690276064565868150784 (-2061100123842858989823/500000000000000000000:ℚ) true)

private def tree_adv330B0Span2p60_15 : ChartTree 3 0 :=
  .leaf leaf_adv330B0Span2p60_15_0

private theorem support_adv330B0Span2p60_15 : ∀ j, ((model_adv330B0Span2p60_15.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p60_15_0_valid : leaf_adv330B0Span2p60_15_0.Valid model_adv330B0Span2p60_15 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p60_15) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p60_15_0 (by decide +kernel)

private theorem valid_adv330B0Span2p60_15 : tree_adv330B0Span2p60_15.Valid model_adv330B0Span2p60_15 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p60_15_0_valid

theorem middlePrimal_replay_adv330B0Span2p60_15 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p60_15.orders model_adv330B0Span2p60_15.signs := by
    simpa only [model_adv330B0Span2p60_15,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p60_15.orders model_adv330B0Span2p60_15.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p60_15.orders model_adv330B0Span2p60_15.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p60_15.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p60_15.extra.eval (chartPoint p X)≤model_adv330B0Span2p60_15.extra.bound := by
    simp only [model_adv330B0Span2p60_15,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p60_15.signs i (model_adv330B0Span2p60_15.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p60_15 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p60_15,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p60_15 valid_adv330B0Span2p60_15

private def model_adv330B0Span2p60_16 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![false,false,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 2219853204568365426397838614459027979507258182604464 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p60_16_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 726258384296137477199709621501968868932715777928595921462533239623671322622915509751732204828641510766313929013388827278448450109911571342323197135847661111208775126852169144272253799763973241499802908573770637377734124480557092898 (-1883586839274643248843/500000000000000000000:ℚ) true)

private def tree_adv330B0Span2p60_16 : ChartTree 2 0 :=
  .leaf leaf_adv330B0Span2p60_16_0

private theorem support_adv330B0Span2p60_16 : ∀ j, ((model_adv330B0Span2p60_16.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p60_16_0_valid : leaf_adv330B0Span2p60_16_0.Valid model_adv330B0Span2p60_16 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p60_16) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p60_16_0 (by decide +kernel)

private theorem valid_adv330B0Span2p60_16 : tree_adv330B0Span2p60_16.Valid model_adv330B0Span2p60_16 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p60_16_0_valid

theorem middlePrimal_replay_adv330B0Span2p60_16 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,false,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p60_16.orders model_adv330B0Span2p60_16.signs := by
    simpa only [model_adv330B0Span2p60_16,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p60_16.orders model_adv330B0Span2p60_16.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p60_16.orders model_adv330B0Span2p60_16.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p60_16.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p60_16.extra.eval (chartPoint p X)≤model_adv330B0Span2p60_16.extra.bound := by
    simp only [model_adv330B0Span2p60_16,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p60_16.signs i (model_adv330B0Span2p60_16.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p60_16 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p60_16,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p60_16 valid_adv330B0Span2p60_16

private def model_adv330B0Span2p60_17 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![false,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 891911332263656569312464983638919584979967437825260 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p60_17_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 758043555145335994686307809310605617932722838166216140443912436584601932559394988067239943977397560468924210754389150635865502917075174819150310526766737224238276331763479864484367343801015910239608392394602857892515636847086698530 (-61438224648943491057/15625000000000000000:ℚ) true)

private def tree_adv330B0Span2p60_17 : ChartTree 2 0 :=
  .leaf leaf_adv330B0Span2p60_17_0

private theorem support_adv330B0Span2p60_17 : ∀ j, ((model_adv330B0Span2p60_17.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p60_17_0_valid : leaf_adv330B0Span2p60_17_0.Valid model_adv330B0Span2p60_17 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p60_17) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p60_17_0 (by decide +kernel)

private theorem valid_adv330B0Span2p60_17 : tree_adv330B0Span2p60_17.Valid model_adv330B0Span2p60_17 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p60_17_0_valid

theorem middlePrimal_replay_adv330B0Span2p60_17 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p60_17.orders model_adv330B0Span2p60_17.signs := by
    simpa only [model_adv330B0Span2p60_17,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p60_17.orders model_adv330B0Span2p60_17.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p60_17.orders model_adv330B0Span2p60_17.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p60_17.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p60_17.extra.eval (chartPoint p X)≤model_adv330B0Span2p60_17.extra.bound := by
    simp only [model_adv330B0Span2p60_17,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p60_17.signs i (model_adv330B0Span2p60_17.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p60_17 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p60_17,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p60_17 valid_adv330B0Span2p60_17
private def model_adv330B0Span2p60_18 : ChartReplay 64 23 4 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 8317945809481394160019631994802369544131421952975111831223846305197234172621114862962507193073863675724837115890705850721001340751487301402844303312166580257997395084664949441539219961544469964025843886020159087605600991353037057041045562806147147701092185925501254904349226128172378369965542988623781537926441548375044066832090772343451699384611888732685325518763516033270327347795915960127979405295428706035238873360752245457171631634862103881033306191231365438022048443931136738870966678897071765091214478388476251919430298951282626013798723040293443808634236757715579355797632460535031240305 j.val
  caps := ![cap_adv330B0Span2p60_0_0,cap_adv330B0Span2p60_0_1,cap_adv330B0Span2p60_0_2,cap_adv330B0Span2p60_0_3]
  extra := asRow 0 0

private def leaf_adv330B0Span2p60_18_0 : ReplayLeaf 23 4 := (decodeReplayLeaf 16 2331151260623037551596026723079299712778656379301700203771675976142835678720093854046093905905690325091655248888908574217746986180564474666835742122084305750576885242405008929437738718200866150397146837448589244592154579221796943250605412464533633 (-1036923137657138909571/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p60_18_1 : ReplayLeaf 23 4 := (decodeReplayLeaf 16 3527081189972288715125323502646154048298945768575066718673230987250855088537545547766599938599779639234815963958655499034720740977567643364747892284869284706474547568599696287973765600146333501896643649695828852522781280336683763108196503668297859 (-1015594089748217466807/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p60_18_2 : ReplayLeaf 23 4 := (decodeReplayLeaf 16 2058076899055112291305782989085243466706428195605671107655013232398449121272263251351876128744065877084878640061354638036904619962425247903642637103405785577471258138112653837923071865643875719319530118865908779685753382251059701709038015508021506 (-419459939625187494531/100000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p60_18_3 : ReplayLeaf 23 4 := (decodeReplayLeaf 16 2399399899065582477554637776507396453794914034211575951169931835546129981410800088519870405558380938018402795806475797169265084571000680709352011914227351458821569352870080366999774547998972984575082425560351096544759873808927223284859729282232833 (-2072064311383906916709/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p60_18_4 : ReplayLeaf 23 4 := (decodeReplayLeaf 16 2392360507485108710736130990485817557558566519455103523532061253794227065679879023667256712155280426572211547848684679421061916551573068200808893746143638757314061423331380124353990733807142951870226686794685919518304667457531367494152646433223170 (-41931310706849915283/10000000000000000000:ℚ) true)

private def tree_adv330B0Span2p60_18 : ChartTree 23 4 :=
  .split 1 false
    (.split 0 false
      (.leaf leaf_adv330B0Span2p60_18_0)
      (.split 0 true
        (.leaf leaf_adv330B0Span2p60_18_1)
        (.leaf leaf_adv330B0Span2p60_18_2)))
    (.split 1 true
      (.leaf leaf_adv330B0Span2p60_18_3)
      (.leaf leaf_adv330B0Span2p60_18_4))

private theorem support_adv330B0Span2p60_18 : ∀ j, ((model_adv330B0Span2p60_18.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p60_18_0_valid : leaf_adv330B0Span2p60_18_0.Valid model_adv330B0Span2p60_18 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p60_18) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false) leaf_adv330B0Span2p60_18_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p60_18_1_valid : leaf_adv330B0Span2p60_18_1.Valid model_adv330B0Span2p60_18 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p60_18) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false) leaf_adv330B0Span2p60_18_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p60_18_2_valid : leaf_adv330B0Span2p60_18_2.Valid model_adv330B0Span2p60_18 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p60_18) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true) leaf_adv330B0Span2p60_18_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p60_18_3_valid : leaf_adv330B0Span2p60_18_3.Valid model_adv330B0Span2p60_18 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p60_18) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false) leaf_adv330B0Span2p60_18_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p60_18_4_valid : leaf_adv330B0Span2p60_18_4.Valid model_adv330B0Span2p60_18 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p60_18) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true) leaf_adv330B0Span2p60_18_4 (by decide +kernel)

private theorem valid_adv330B0Span2p60_18 : tree_adv330B0Span2p60_18.Valid model_adv330B0Span2p60_18 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv330B0Span2p60_18_0_valid,⟨leaf_adv330B0Span2p60_18_1_valid,leaf_adv330B0Span2p60_18_2_valid⟩⟩,⟨leaf_adv330B0Span2p60_18_3_valid,leaf_adv330B0Span2p60_18_4_valid⟩⟩

theorem middlePrimal_replay_adv330B0Span2p60_18 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,false,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p60_18.orders model_adv330B0Span2p60_18.signs := by
    simpa only [model_adv330B0Span2p60_18,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p60_18.orders model_adv330B0Span2p60_18.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p60_18.orders model_adv330B0Span2p60_18.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p60_18.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p60_0_0_valid
    · exact cap_adv330B0Span2p60_0_1_valid
    · exact cap_adv330B0Span2p60_0_2_valid
    · exact cap_adv330B0Span2p60_0_3_valid
  have hExtra : model_adv330B0Span2p60_18.extra.eval (chartPoint p X)≤model_adv330B0Span2p60_18.extra.bound := by
    simp only [model_adv330B0Span2p60_18,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p60_18.signs i (model_adv330B0Span2p60_18.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p60_18 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p60_18,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p60_18 valid_adv330B0Span2p60_18
private def cap_adv330B0Span2p60_19_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(5576667/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p60_19_4_valid : cap_adv330B0Span2p60_19_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p60_19_4) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p60_19_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(10199801/25000000:ℚ),(22264879/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p60_19_5_valid : cap_adv330B0Span2p60_19_5.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p60_19_5) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p60_19 : ChartReplay 64 36 6 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 36647523554564807272255741450885225597897184134523625353294465225015045369115051832715057242681014623210005755864045416314462675262834293555233905525103038469577099758397273050276126089021831477030245190280191916591486027460101893381119819998858168380538861939297457488293972424693446447081025624906487061436132525523505637759204922759524746339997525753481721128356973415897184689476357411060878222893309210380989238679876209033614844465158280307387889742846856912493892829021738766130638805858389391077423496909990440088896808178136321622262026706181887933018467833927024776931725710723603424787654808991012228923770258624737318858928196725078233150056915307859890390731201853262988690311157395797159573104103086799135904529921630667703294294144091429152380866359294488319323309168699297736664806662459774507493104610195794364698531391332125639824266844018478157542338504488183356162027982278783187898041539105252558472379328201868 j.val
  caps := ![cap_adv330B0Span2p60_0_0,cap_adv330B0Span2p60_0_1,cap_adv330B0Span2p60_0_2,cap_adv330B0Span2p60_0_4,cap_adv330B0Span2p60_19_4,cap_adv330B0Span2p60_19_5]
  extra := asRow 0 0

private def leaf_adv330B0Span2p60_19_0 : ReplayLeaf 36 6 := (decodeReplayLeaf 16 2455994905987032943895021271979541733043507152514586159258219799036129496496491867537793980465272101207073220463376763763657873245489812329257299487148787176916996267896896239113844391130699159333693025141925927871930886802423888092750657600528513 (-1034631890649894282567/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p60_19_1 : ReplayLeaf 36 6 := (decodeReplayLeaf 16 3434401259210848951034469936699969844892983546507678776429111934572076492746126222253223794047726837313746170121616469638330746343231202255788211382269444245011121272370909033621386271867366658707317292401197642904357352473960215596327772173516931 (-2020550876463602594061/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p60_19_2 : ReplayLeaf 36 6 := (decodeReplayLeaf 16 2563798596749391667682522796299275192188225310371798623779153146774612071260281052330931605671101292146605701820765308670325229544053794120376809085739220189769064127801464604426326528705881332403835349401601294645932805147296888713781544891097346 (-521292225484532942637/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p60_19_3 : ReplayLeaf 36 6 := (decodeReplayLeaf 16 2418836848574250415555368159032000647208726304736737873921031113944359152526209900714219475068624315561077870797293881784007100781678154091294390336957108114891064269951205888268414659663352166626313365301731716579409430774768853069478054764036231 (-1034270647590743541447/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p60_19_4 : ReplayLeaf 36 6 := (decodeReplayLeaf 16 2403356427941966908988610043988969169413338252964343400868470508684614638934286791341594629903350307623843146459187242630093460461190372196802915410593128603348528330822324736996465164697119715391753984931808634616486214591999222089593937606365313 (-2089722155589418238967/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p60_19_5 : ReplayLeaf 36 6 := (decodeReplayLeaf 16 2495144042928245030250840281899699575256507110213011688505115398922969110310887371758057282067327743475440428763690038523795751752971553767369559302986876166913955354779208619951131415528878893675264308719140128613581412821229994370116285860102275 (-2052966226631170751499/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p60_19_6 : ReplayLeaf 36 6 := (decodeReplayLeaf 16 1593217731495050535818786037977642437912455158860290633829317972532692088153276622740943634138617216465218404464872735541082710067513816148604847212839455569121603409530517679663371700583118814007692647705014178443824439196518470966366497556549890 (-261300497218135708803/62500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p60_19_7 : ReplayLeaf 36 6 := (decodeReplayLeaf 16 2257858034839636788918158660312187466080873378786943097239179832645673444603543865994933744869318393260817719314337966725687361931211220889343815205990891027027016145532736597884418759211856183419871327049592526426154465430195559323429957080797322 (-414400095724577372931/100000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p60_19_8 : ReplayLeaf 36 6 := (decodeReplayLeaf 16 2875084874573669564751626850786308611477735039015881720705235304220617131309828965993925863813102952237742259868552322502557477378879106518579279431322194841496683336914975158649975303707043975904350887200751203054025225420740749468768047981580421 (-1028805472579166148837/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p60_19_9 : ReplayLeaf 36 6 := (decodeReplayLeaf 16 2693940839129045739015252494045063823137884991744605445919292651906892288716514845740246880559368660966640281304317575902613503114439607204075366726643465822310497200349437371221659898103070028004360256277302328435179765910436733203127971815657607 (-401924718239311127271/100000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p60_19_10 : ReplayLeaf 36 6 := (decodeReplayLeaf 16 1795297535020652385581482555785580725700934313517406689097560405361159291873289802627487575460476407312299275943215505624968351673174605703226860417860194941298346545005177684554231052280434074475329422767690446634392812195864829047325329507357186 (-2091733457858248357053/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p60_19_11 : ReplayLeaf 36 6 := (decodeReplayLeaf 16 1535503461885338694570827907282971552388988274380943819756292307676010637611943110325760525418043319345748992242263003127174096803985932976919459994690879313302200058461584548229312203174782438330601717222325084799323761253658673234225470388511234 (-2084001281738291394153/500000000000000000000:ℚ) true)

private def tree_adv330B0Span2p60_19 : ChartTree 36 6 :=
  .split 2 false
    (.split 1 false
      (.split 0 false
        (.leaf leaf_adv330B0Span2p60_19_0)
        (.split 0 true
          (.leaf leaf_adv330B0Span2p60_19_1)
          (.leaf leaf_adv330B0Span2p60_19_2)))
      (.split 1 true
        (.leaf leaf_adv330B0Span2p60_19_3)
        (.split 2 true
          (.split 0 false
            (.leaf leaf_adv330B0Span2p60_19_4)
            (.split 0 true
              (.leaf leaf_adv330B0Span2p60_19_5)
              (.leaf leaf_adv330B0Span2p60_19_6)))
          (.leaf leaf_adv330B0Span2p60_19_7))))
    (.split 1 false
      (.leaf leaf_adv330B0Span2p60_19_8)
      (.split 1 true
        (.leaf leaf_adv330B0Span2p60_19_9)
        (.split 2 true
          (.leaf leaf_adv330B0Span2p60_19_10)
          (.leaf leaf_adv330B0Span2p60_19_11))))

private theorem support_adv330B0Span2p60_19 : ∀ j, ((model_adv330B0Span2p60_19.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p60_19_0_valid : leaf_adv330B0Span2p60_19_0.Valid model_adv330B0Span2p60_19 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p60_19) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false false) leaf_adv330B0Span2p60_19_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p60_19_1_valid : leaf_adv330B0Span2p60_19_1.Valid model_adv330B0Span2p60_19 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p60_19) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 0 true false) leaf_adv330B0Span2p60_19_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p60_19_2_valid : leaf_adv330B0Span2p60_19_2.Valid model_adv330B0Span2p60_19 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p60_19) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 0 true true) leaf_adv330B0Span2p60_19_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p60_19_3_valid : leaf_adv330B0Span2p60_19_3.Valid model_adv330B0Span2p60_19 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p60_19) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) leaf_adv330B0Span2p60_19_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p60_19_4_valid : leaf_adv330B0Span2p60_19_4.Valid model_adv330B0Span2p60_19 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p60_19) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false) leaf_adv330B0Span2p60_19_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p60_19_5_valid : leaf_adv330B0Span2p60_19_5.Valid model_adv330B0Span2p60_19 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p60_19) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true false) leaf_adv330B0Span2p60_19_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p60_19_6_valid : leaf_adv330B0Span2p60_19_6.Valid model_adv330B0Span2p60_19 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p60_19) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true true) leaf_adv330B0Span2p60_19_6 (by decide +kernel)
private theorem leaf_adv330B0Span2p60_19_7_valid : leaf_adv330B0Span2p60_19_7.Valid model_adv330B0Span2p60_19 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p60_19) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) leaf_adv330B0Span2p60_19_7 (by decide +kernel)
private theorem leaf_adv330B0Span2p60_19_8_valid : leaf_adv330B0Span2p60_19_8.Valid model_adv330B0Span2p60_19 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p60_19) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false) leaf_adv330B0Span2p60_19_8 (by decide +kernel)
private theorem leaf_adv330B0Span2p60_19_9_valid : leaf_adv330B0Span2p60_19_9.Valid model_adv330B0Span2p60_19 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p60_19) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true false) leaf_adv330B0Span2p60_19_9 (by decide +kernel)
private theorem leaf_adv330B0Span2p60_19_10_valid : leaf_adv330B0Span2p60_19_10.Valid model_adv330B0Span2p60_19 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p60_19) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false) leaf_adv330B0Span2p60_19_10 (by decide +kernel)
private theorem leaf_adv330B0Span2p60_19_11_valid : leaf_adv330B0Span2p60_19_11.Valid model_adv330B0Span2p60_19 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p60_19) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true) leaf_adv330B0Span2p60_19_11 (by decide +kernel)

private theorem valid_adv330B0Span2p60_19 : tree_adv330B0Span2p60_19.Valid model_adv330B0Span2p60_19 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv330B0Span2p60_19_0_valid,⟨leaf_adv330B0Span2p60_19_1_valid,leaf_adv330B0Span2p60_19_2_valid⟩⟩,⟨leaf_adv330B0Span2p60_19_3_valid,⟨⟨leaf_adv330B0Span2p60_19_4_valid,⟨leaf_adv330B0Span2p60_19_5_valid,leaf_adv330B0Span2p60_19_6_valid⟩⟩,leaf_adv330B0Span2p60_19_7_valid⟩⟩⟩,⟨leaf_adv330B0Span2p60_19_8_valid,⟨leaf_adv330B0Span2p60_19_9_valid,⟨leaf_adv330B0Span2p60_19_10_valid,leaf_adv330B0Span2p60_19_11_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv330B0Span2p60_19 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p60_19.orders model_adv330B0Span2p60_19.signs := by
    simpa only [model_adv330B0Span2p60_19,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p60_19.orders model_adv330B0Span2p60_19.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p60_19.orders model_adv330B0Span2p60_19.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p60_19.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p60_0_0_valid
    · exact cap_adv330B0Span2p60_0_1_valid
    · exact cap_adv330B0Span2p60_0_2_valid
    · exact cap_adv330B0Span2p60_0_4_valid
    · exact cap_adv330B0Span2p60_19_4_valid
    · exact cap_adv330B0Span2p60_19_5_valid
  have hExtra : model_adv330B0Span2p60_19.extra.eval (chartPoint p X)≤model_adv330B0Span2p60_19.extra.bound := by
    simp only [model_adv330B0Span2p60_19,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p60_19.signs i (model_adv330B0Span2p60_19.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p60_19 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p60_19,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p60_19 valid_adv330B0Span2p60_19

private def model_adv330B0Span2p60_20 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 1233682120265438553249356942913147754660128277690988 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p60_20_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 14 168232526380802717938472384583612902729717078083087137267272555064592967394027773112914004885279197775746019165874298985102832906922272212114743562100590406110466300580416819900490111820032394237791859808480525590562 (-1965007499626260771/500000000000000000:ℚ) true)

private def tree_adv330B0Span2p60_20 : ChartTree 2 0 :=
  .leaf leaf_adv330B0Span2p60_20_0

private theorem support_adv330B0Span2p60_20 : ∀ j, ((model_adv330B0Span2p60_20.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p60_20_0_valid : leaf_adv330B0Span2p60_20_0.Valid model_adv330B0Span2p60_20 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p60_20) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p60_20_0 (by decide +kernel)

private theorem valid_adv330B0Span2p60_20 : tree_adv330B0Span2p60_20.Valid model_adv330B0Span2p60_20 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p60_20_0_valid

theorem middlePrimal_replay_adv330B0Span2p60_20 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,false,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p60_20.orders model_adv330B0Span2p60_20.signs := by
    simpa only [model_adv330B0Span2p60_20,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p60_20.orders model_adv330B0Span2p60_20.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p60_20.orders model_adv330B0Span2p60_20.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p60_20.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p60_20.extra.eval (chartPoint p X)≤model_adv330B0Span2p60_20.extra.bound := by
    simp only [model_adv330B0Span2p60_20,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p60_20.signs i (model_adv330B0Span2p60_20.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p60_20 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p60_20,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p60_20 valid_adv330B0Span2p60_20

private def model_adv330B0Span2p60_21 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 1233682120265438553249356942913147754660128277690988 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p60_21_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 14 168232526380802709200571659475166976352145805080756374578052546913749413450592958268818701920884825793625074467719513948963450420049336399375369995242599824134324261221505756538195706831613036012272169616857337442338 (-1965007533703403733/500000000000000000:ℚ) true)

private def tree_adv330B0Span2p60_21 : ChartTree 2 0 :=
  .leaf leaf_adv330B0Span2p60_21_0

private theorem support_adv330B0Span2p60_21 : ∀ j, ((model_adv330B0Span2p60_21.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p60_21_0_valid : leaf_adv330B0Span2p60_21_0.Valid model_adv330B0Span2p60_21 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p60_21) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p60_21_0 (by decide +kernel)

private theorem valid_adv330B0Span2p60_21 : tree_adv330B0Span2p60_21.Valid model_adv330B0Span2p60_21 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p60_21_0_valid

theorem middlePrimal_replay_adv330B0Span2p60_21 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p60_21.orders model_adv330B0Span2p60_21.signs := by
    simpa only [model_adv330B0Span2p60_21,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p60_21.orders model_adv330B0Span2p60_21.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p60_21.orders model_adv330B0Span2p60_21.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p60_21.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p60_21.extra.eval (chartPoint p X)≤model_adv330B0Span2p60_21.extra.bound := by
    simp only [model_adv330B0Span2p60_21,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p60_21.signs i (model_adv330B0Span2p60_21.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p60_21 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p60_21,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p60_21 valid_adv330B0Span2p60_21
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (33/10 : ℝ)≤p) (hb : p≤(67/20 : ℝ))
    (i : Fin 22) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 22 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]]]
    let S : Fin 22 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,true,false],![false,true,false]],![![true,true,true],![false,true,false],![true,false,false]],![![true,true,true],![false,true,false],![false,false,false]],![![true,true,true],![false,false,true],![false,true,true]],![![true,true,true],![false,false,true],![false,true,false]],![![true,true,true],![false,false,true],![false,false,true]],![![true,true,true],![false,false,true],![false,true,true]],![![true,true,true],![false,false,true],![false,false,true]],![![true,true,true],![false,false,true],![false,true,false]],![![true,true,true],![false,false,true],![false,false,false]],![![true,true,true],![false,false,true],![true,false,true]],![![true,true,true],![false,false,true],![true,false,false]],![![true,true,true],![false,false,true],![false,false,true]],![![true,true,true],![false,false,true],![false,false,false]],![![true,true,true],![false,false,true],![true,false,true]],![![true,true,true],![false,false,true],![false,false,true]],![![true,true,true],![false,false,true],![true,false,false]],![![true,true,true],![false,false,true],![false,false,false]],![![true,true,true],![false,false,true],![false,true,true]],![![true,true,true],![false,false,true],![false,false,true]],![![true,true,true],![false,false,true],![false,true,false]],![![true,true,true],![false,false,true],![false,false,false]]]
    OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B0Span2p60_0 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p60_1 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p60_2 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p60_3 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p60_4 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p60_5 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p60_6 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p60_7 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p60_8 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p60_9 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p60_10 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p60_11 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p60_12 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p60_13 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p60_14 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p60_15 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p60_16 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p60_17 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p60_18 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p60_19 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p60_20 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p60_21 p ha hb X h

#print axioms solution
