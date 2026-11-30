-- Prove2me | solution 1 for Hlawka330.advB0Span2p97
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:38:32.248204+00:00
-- url     : https://prove2.me/submissions/c919a049-37af-4d6e-9be9-12e456d9103d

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
private def cap_adv330B0Span2p97_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(5947413/100000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p97_0_0_valid : cap_adv330B0Span2p97_0_0.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p97_0_0) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p97_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p97_0_1_valid : cap_adv330B0Span2p97_0_1.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p97_0_1) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p97_0_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(10199801/25000000:ℚ),(5576667/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p97_0_2_valid : cap_adv330B0Span2p97_0_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p97_0_2) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p97_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p97_0_3_valid : cap_adv330B0Span2p97_0_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p97_0_3) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p97_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(22264879/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p97_0_4_valid : cap_adv330B0Span2p97_0_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p97_0_4) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p97_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(5576667/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p97_0_5_valid : cap_adv330B0Span2p97_0_5.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p97_0_5) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p97_0_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1336178964321/2000000000000:ℚ),(9738273/25000000:ℚ),(9738273/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p97_0_6_valid : cap_adv330B0Span2p97_0_6.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p97_0_6) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p97_0 : ChartReplay 64 28 7 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![true,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 44889947107562211880570566205089039256784880556705471317059587608852381861861261727555319133087963379450755847277648193301920457200960269248131845362741185026780095947031135233364668125264076716702809477585483191447701364618017056682973980557236302972778929815221374603837151579217681003861550904191787697799177538328279461972890774315132516030013548684602767543182266726347035315410475415797179956015564057287742902198803873604647437287355638829925592402661065257738461400524074424293790746464849829556469586655098569675369722815276831668958998555370065422079935941413571880113180753394159915257046798026986531595789458998486569717476720430294465649054945986345681132952566114891614372138310065802066194913860083828665089078 j.val
  caps := ![cap_adv330B0Span2p97_0_0,cap_adv330B0Span2p97_0_1,cap_adv330B0Span2p97_0_2,cap_adv330B0Span2p97_0_3,cap_adv330B0Span2p97_0_4,cap_adv330B0Span2p97_0_5,cap_adv330B0Span2p97_0_6]
  extra := asRow 0 0

private def leaf_adv330B0Span2p97_0_0 : ReplayLeaf 28 7 := (decodeReplayLeaf 16 301397066153338202436742254375308301360022479916688498719072671515341809862846620116754876960261913345302526722371330102106123818236094844322311597075707328983264951377159328873615060004163065356857613523100789857101450953121815960207982992429312 (-2063658545635241997639/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p97_0_1 : ReplayLeaf 28 7 := (decodeReplayLeaf 16 1084113761620487180447260923457860087095200635595435410478122632077872309257653452340398893622334516537934328480997341327715826306339759646504250082473642525046880779461880418666686552201849393473027365039648060737628956008191798228197859326996738 (-40109945233148211/10000000000000000:ℚ) true)
private def leaf_adv330B0Span2p97_0_2 : ReplayLeaf 28 7 := (decodeReplayLeaf 16 1299825643433896203411632001639238101246634624094822527659118686360428161716807639796258385205262243851951206200493594504038701226814604239102241808061234595835416530346743623668846474241132582073502161997482777154797690589297258563076053889847426 (-104777393566505167017/25000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p97_0_3 : ReplayLeaf 28 7 := (decodeReplayLeaf 16 1156317626592848259063362446563692526393762243119000707021609247406858597110398970852243474395105085969894909197678447340372382903656952893970724245822118745620845491604126455677272316221082780319482697027190432608582238777729111239629593844674820 (-2091950330627075088987/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p97_0_4 : ReplayLeaf 28 7 := (decodeReplayLeaf 16 592456911978867908092860369820466464739198409039512673649429305872961164618702076860180208418814572134878347904731136769129876296642440791140192907331474008276277259898839417280027682002423001940943117803436077732233251444571039191713201975070979 (-2044462730388919897767/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p97_0_5 : ReplayLeaf 28 7 := (decodeReplayLeaf 16 884478827261791085593948564858053498581900295842661377603489362967397319519432507483261494932121592050835981355919343611164146127440506814677061872240879313744715976776130694297246935237471496519556014002841174914817516615364340732776975760331011 (-523714792829829255129/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p97_0_6 : ReplayLeaf 28 7 := (decodeReplayLeaf 16 2142986170637630263950839532142588246212116056062974055969672231114894446711403475259971099977126806540156100476367234210422465695969547700331487570194160243736897139741731347824961699300179742065347824112355032522705199155060082372553209420488834 (-991074622217692361007/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p97_0_7 : ReplayLeaf 28 7 := (decodeReplayLeaf 16 3300798681997569599079594296802021254787790713636333059776682581693789120131751424938094874179122555899954754936692304583978784224828737926560241445976223730804904194837208625695682381420687649477306101362887396030573876117671002881620558809018498 (-1900875840934477137033/500000000000000000000:ℚ) true)

private def tree_adv330B0Span2p97_0 : ChartTree 28 7 :=
  .split 1 true
    (.split 0 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_adv330B0Span2p97_0_0)
          (.leaf leaf_adv330B0Span2p97_0_1))
        (.leaf leaf_adv330B0Span2p97_0_2))
      (.leaf leaf_adv330B0Span2p97_0_3))
    (.split 2 true
      (.split 0 true
        (.split 1 false
          (.leaf leaf_adv330B0Span2p97_0_4)
          (.leaf leaf_adv330B0Span2p97_0_5))
        (.leaf leaf_adv330B0Span2p97_0_6))
      (.leaf leaf_adv330B0Span2p97_0_7))

private theorem support_adv330B0Span2p97_0 : ∀ j, ((model_adv330B0Span2p97_0.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p97_0_0_valid : leaf_adv330B0Span2p97_0_0.Valid model_adv330B0Span2p97_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p97_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_adv330B0Span2p97_0_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p97_0_1_valid : leaf_adv330B0Span2p97_0_1.Valid model_adv330B0Span2p97_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p97_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_adv330B0Span2p97_0_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p97_0_2_valid : leaf_adv330B0Span2p97_0_2.Valid model_adv330B0Span2p97_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p97_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true) leaf_adv330B0Span2p97_0_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p97_0_3_valid : leaf_adv330B0Span2p97_0_3.Valid model_adv330B0Span2p97_0 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p97_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) leaf_adv330B0Span2p97_0_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p97_0_4_valid : leaf_adv330B0Span2p97_0_4.Valid model_adv330B0Span2p97_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p97_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 false false) leaf_adv330B0Span2p97_0_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p97_0_5_valid : leaf_adv330B0Span2p97_0_5.Valid model_adv330B0Span2p97_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p97_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 false true) leaf_adv330B0Span2p97_0_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p97_0_6_valid : leaf_adv330B0Span2p97_0_6.Valid model_adv330B0Span2p97_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p97_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true true) leaf_adv330B0Span2p97_0_6 (by decide +kernel)
private theorem leaf_adv330B0Span2p97_0_7_valid : leaf_adv330B0Span2p97_0_7.Valid model_adv330B0Span2p97_0 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p97_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true true) leaf_adv330B0Span2p97_0_7 (by decide +kernel)

private theorem valid_adv330B0Span2p97_0 : tree_adv330B0Span2p97_0.Valid model_adv330B0Span2p97_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv330B0Span2p97_0_0_valid,leaf_adv330B0Span2p97_0_1_valid⟩,leaf_adv330B0Span2p97_0_2_valid⟩,leaf_adv330B0Span2p97_0_3_valid⟩,⟨⟨⟨leaf_adv330B0Span2p97_0_4_valid,leaf_adv330B0Span2p97_0_5_valid⟩,leaf_adv330B0Span2p97_0_6_valid⟩,leaf_adv330B0Span2p97_0_7_valid⟩⟩

theorem middlePrimal_replay_adv330B0Span2p97_0 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p97_0.orders model_adv330B0Span2p97_0.signs := by
    simpa only [model_adv330B0Span2p97_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p97_0.orders model_adv330B0Span2p97_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p97_0.orders model_adv330B0Span2p97_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p97_0.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p97_0_0_valid
    · exact cap_adv330B0Span2p97_0_1_valid
    · exact cap_adv330B0Span2p97_0_2_valid
    · exact cap_adv330B0Span2p97_0_3_valid
    · exact cap_adv330B0Span2p97_0_4_valid
    · exact cap_adv330B0Span2p97_0_5_valid
    · exact cap_adv330B0Span2p97_0_6_valid
  have hExtra : model_adv330B0Span2p97_0.extra.eval (chartPoint p X)≤model_adv330B0Span2p97_0.extra.bound := by
    simp only [model_adv330B0Span2p97_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p97_0.signs i (model_adv330B0Span2p97_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p97_0 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p97_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p97_0 valid_adv330B0Span2p97_0
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (33/10 : ℝ)≤p) (hb : p≤(67/20 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![1,2,0]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![false,false,false]]]
    OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B0Span2p97_0 p ha hb X h

#print axioms solution
