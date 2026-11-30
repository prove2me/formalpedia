-- Prove2me | solution 1 for Hlawka330.advB0Span2p10
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:20:26.802639+00:00
-- url     : https://prove2.me/submissions/719bc459-731f-4093-81dc-fa46f928e0ad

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
private def cap_adv330B0Span2p10_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(5947413/100000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p10_0_0_valid : cap_adv330B0Span2p10_0_0.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p10_0_0) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p10_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(5576667/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p10_0_1_valid : cap_adv330B0Span2p10_0_1.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p10_0_1) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p10_0_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(10199801/25000000:ℚ),(5576667/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p10_0_2_valid : cap_adv330B0Span2p10_0_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p10_0_2) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p10_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(22264879/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p10_0_3_valid : cap_adv330B0Span2p10_0_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p10_0_3) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p10_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1336178964321/2000000000000:ℚ),(9738273/25000000:ℚ),(9738273/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p10_0_4_valid : cap_adv330B0Span2p10_0_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p10_0_4) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p10_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(451176301351/625000000000:ℚ),(7048643/25000000:ℚ),(9738273/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p10_0_5_valid : cap_adv330B0Span2p10_0_5.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p10_0_5) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(967480405287/2500000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(967480405287/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p10_0_6 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(46536669259/80000000000:ℚ),(49711611/100000000:ℚ),(34712277/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p10_0_6_valid : cap_adv330B0Span2p10_0_6.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p10_0_6) (p:=(33/10:ℚ)) (caps:=![⟨(967480405287/2500000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(967480405287/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p10_0 : ChartReplay 64 118 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,true,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 3608223874037210315250937968433597716334483260289893258627912863567569038568531112839078757420230397826206062693618407619648948337986265019269799644230412337878802265782647562620495483286462947301386317301840379764210357038676130048959566662537192965156499409979848058746290012489920466549754644797990946680482053347266927522049935888488139707649133227651522117442843546714764647678079848945734761966509704338062209241183624017589612782854165268848012964458096472708267424516144382362798308495485971406925809498991382347904121285060962538554475072363590024446345074231002973206709247853433601452222136900754725683702875474931634584577052027773165917453211997913230163031052319841717496676884905195617218251755632570717187489730142028037045094642497039097994079236741828618662507254584403212103615392283291685964660068674697698607289505648805372289085511387490521040014669514214168377957139299692417972112934551957831268374614377482606948528769798991528998832225537373034796407581197852974242945292785434896655298283888079164324077984329859977000267522467918602368754819116526135158840729285349695395952391346044015797883931307563023830910278415392244744456815552866852883554269257316397400292785446986179912381633179871478537473841548294540118248402482860395700899690190239139870127418239351984933085517685532736952732449089209368716728871468796548960112054636199051985692686397244234919557072049756800346386662867653539113005036964642798594661012878886652936816014431440884356676757291302711883868152878850448238253393399386349397601318256899537809073544374441626724504653530398545876731075697055296022583219684796467969600702196856508309328495492004900126431773428285071961070906103048216575793070565666567002444015226959923488693950128560183173211165661560182798047411570234005214577336619791023723881236878076736384753848286358694402807592067474236363179503249915653349402555976858738104040132926792567289570754530496818082593476955466982444159246690993037679724419414959307557975488791226842567972930800705739885325254467344028687205664163224232317457329245529306636090171288267236613054356485101029379527849679908420607061579396613973826840327462606704251440245775704636824951232899486371184967434925663756405505177945270217109726139022272143038144374469222111440735318481437127099301010267737018526453180520475507131724669514147908213034133631524971800502905786323572844529294755371405952020410432227156431140916387481501241409246282358626228934753762631414111992416332261385520804502769153903838762266841329788299438031532045298889838675354341737954014288290321328500044484625108177599384251950153308420981566117062927735665514128921686241354582801524972196170578668864089857583648714741254454257347349834372379264216810869048020903490726510489161546487505409479683973682629962606882987026963078847367617190956998457863020589469885203879246552812219710190581232828822764401985251135456003939496532966736875293440404710703233445287002825239177373636314047571611032142033844772942623075724387718640520141991425775533772086575747000598237215780630759 j.val
  caps := ![cap_adv330B0Span2p10_0_0,cap_adv330B0Span2p10_0_1,cap_adv330B0Span2p10_0_2,cap_adv330B0Span2p10_0_3,cap_adv330B0Span2p10_0_4,cap_adv330B0Span2p10_0_5,cap_adv330B0Span2p10_0_6]
  extra := asRow 0 0

private def leaf_adv330B0Span2p10_0_0 : ReplayLeaf 118 7 := (decodeReplayLeaf 12 5487349074283519451088343292272480199807754759509081269991296633009938890532095206757724655429859330647829536235947129390325515856827987837524774593511782709994086531846826702477099264 (-2084851406730983351547/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p10_0_1 : ReplayLeaf 118 7 := (decodeReplayLeaf 16 1035684780249354102747621758639438615949255697631656123190448238790047472540080036496395653174617749296289898567938521194777553955741743679685275976090190814108308614520170013768646606078356827078416259709701778337049051547702945311778921342607489 (-127890547162554997743/31250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p10_0_2 : ReplayLeaf 118 7 := (decodeReplayLeaf 16 313530638432012815076409970368124742535723064476562654704217599094460172967775525281748981786815771370792863626474064071043716691100524863691126777187714492579606261102719016521387803671049619803496979367186635872714954109772639493986354491425024 (-16377216391940574423/3906250000000000000:ℚ) true)
private def leaf_adv330B0Span2p10_0_3 : ReplayLeaf 118 7 := (decodeReplayLeaf 16 543762356095399443766005117066360408436211039135674199497142231385953235054838237232028165705281253923227088898926178701332720625981513299325662439081989262354429459449317691540125089742514255008195330292090004422932744904153644227643397806752000 (-13099284954388474737/3125000000000000000:ℚ) true)
private def leaf_adv330B0Span2p10_0_4 : ReplayLeaf 118 7 := (decodeReplayLeaf 16 319056937721781185728940252936505558947503772916744426204336156048790868453999534419064945895022035760276450401445973459563355975252208146868901886445033112265442938646095071502927571027957332984512866806280360683504820356174637324221803127877888 (-8218479447043275579/2000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p10_0_5 : ReplayLeaf 118 7 := (decodeReplayLeaf 16 346425438304497348815544783515990142520466645935537047150895261932252618486198326920416554292769564910001114950917889619340948150486774459233136094883892625448198572985997838942736628151733024328128803180857383011515628632436777074802593199419522 (-1036922639009751068163/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p10_0_6 : ReplayLeaf 118 7 := (decodeReplayLeaf 16 294469129392233043202777286284382507961259408475837984182524086018348811504521622622895776417602793401644361423712231451777573069360230960487816090917058438431077635483808167655920418413663707740680399067549894745213539195496051688179514774765826 (-1048329648247947485163/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p10_0_7 : ReplayLeaf 118 7 := (decodeReplayLeaf 16 561901829811313620449985183490679353476094389807044378376370353798866987165514683136563420085560862790864218454828568567755396069265606857127524226908659589593904674655050207154431628667378842967004266495999752973173729306470657751606123937952002 (-1047932953908905587707/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p10_0_8 : ReplayLeaf 118 7 := (decodeReplayLeaf 16 345764888124740087768781058069310080107786592810633632631745596395916249824438570180768070979449616654028426014822070727647561956048547287942732732158087675772674776821640083008652517497447287215653235280876275913097391244578474414681407369883777 (-1026943353727246345833/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p10_0_9 : ReplayLeaf 118 7 := (decodeReplayLeaf 11 1405726010502290355020576430843777108335582791235073466979570991419362784679459276718103486299411940147738124651220200465191103700751027318606483464745612418627678667010 (-25989705767548380117/6250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p10_0_10 : ReplayLeaf 118 7 := (decodeReplayLeaf 16 2800744015163296792099775422429947631044056717690619380002096212473277475291118413406798796040069821139020505919784427301305352161595606761858803091407224406972461138343522623683039502488450412453245070394476149461965235311960916581557743586017540 (-209293766095479680031/50000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p10_0_11 : ReplayLeaf 118 7 := (decodeReplayLeaf 16 2267303407518467002662564881821756444132783958019249738610055299313850920814006954550262633089730195665578135435284669273187486430347898532516094938857162727244981994332091229268875894976370964416073129653039864600153352304074348763627498644865284 (-12982774515052419/3125000000000000:ℚ) true)
private def leaf_adv330B0Span2p10_0_12 : ReplayLeaf 118 7 := (decodeReplayLeaf 16 1341229116238981258816564581438938364199907815104438137508526225742997641424482631877304555375097009052628897821847830630132483218639073683998807011097841941027498825243652877508710270086555415301760089981653970360258703441408570596336851212206340 (-2616569761776477/625000000000000:ℚ) true)
private def leaf_adv330B0Span2p10_0_13 : ReplayLeaf 118 7 := (decodeReplayLeaf 16 1274165769455742490788274820154901027315312233890393701033713511630224285835723612172433272047128966705964778022416106338567007646991666600870113268379548666078164030477947657276424091164605000521865079998431748306067181588115072628391406723039492 (-3337763535489199719/800000000000000000:ℚ) true)
private def leaf_adv330B0Span2p10_0_14 : ReplayLeaf 118 7 := (decodeReplayLeaf 16 1614681757391314870191912198666118737420414276567586375116568650324659187953291578439813083103517469345394310452841441995059160979383103374612421615973035719713769237417210608200818442645805986533136305428246989372183027164928654648440016240541952 (-409917827192033531043/100000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p10_0_15 : ReplayLeaf 118 7 := (decodeReplayLeaf 16 412937996676807071106732404124207630190411097996495726284459972254188686209128413724322471882970318393613361228752207885817212571390283222103873724982860978451202913489100407608662258069111627115061444305492853231354922981448019890774390800052482 (-2078359329357694834923/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p10_0_16 : ReplayLeaf 118 7 := (decodeReplayLeaf 16 2561449189585988019361045585074411127462286507121105089852945623735997104738985294551155998099473656675252383345113366241154946214249826662213201172354760867500333610551887086867010045365685004357261425564886921488961478654865492408567331129819392 (-2092429543329999726279/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p10_0_17 : ReplayLeaf 118 7 := (decodeReplayLeaf 16 2383381270690225992330037166996402960424009238231618536133661058106699564746101323379305867402091265737814056173210007190485761255599205494920691098860798394929695744046737856511159152922298793191856238323929253237325042376907874277450855812858114 (-259239090924527139/62500000000000000:ℚ) true)
private def leaf_adv330B0Span2p10_0_18 : ReplayLeaf 118 7 := (decodeReplayLeaf 16 1554659130582050638675607675783492861250820345397914075256311332121188719941949051095200134559221475019419653997782828338641612351054186625005914376161231633688016397692488756556353194086301335672272989121915524493891928890203369847670526161641730 (-83728084074881837049/20000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p10_0_19 : ReplayLeaf 118 7 := (decodeReplayLeaf 16 1748551888683713602659137676031286627260227457145178980380896074262494447268135890035696225633503556849489015561569213730272947492656397018181047437108437856508592767991746447871070058775779056613194054370347686418822100182076878650677733846319362 (-2085301484099795097/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p10_0_20 : ReplayLeaf 118 7 := (decodeReplayLeaf 13 11314508059767956035679855706640300133653695011579695060160384577423459783531033791516300838262619347602175408848164034863273525863629998463853195445975770336471851762757256166195908357918490954416257 (-249243565566976622301/62500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p10_0_21 : ReplayLeaf 118 7 := (decodeReplayLeaf 16 1583155280964932862922466945089229504704902985581592487190513473808996719317693352738533399571543384498477144131147926803801606712096274197289511159568885323279327144546072544413165117855908619308890722063817187812549020250861339962893980903047428 (-417818492048189469/100000000000000000:ℚ) true)
private def leaf_adv330B0Span2p10_0_22 : ReplayLeaf 118 7 := (decodeReplayLeaf 16 1630256337680531218211917778640786800926213237949494644663001330814362070255062756359443220211614088045056362962654228855473252157486248391298571979102787063445723207365241529151407069365586795702910677288603557698611933438888436567047314331992193 (-65020597375418869041/15625000000000000000:ℚ) true)
private def leaf_adv330B0Span2p10_0_23 : ReplayLeaf 118 7 := (decodeReplayLeaf 16 670137613118309705765700017640073444646294128376536825507799032765751071251456156123243473812862229196678450399522950115041416164689340307981693889817675472555891835329842138345800924805296670139040500635884173689614758110550083168543128850432260 (-522203159548541122671/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p10_0_24 : ReplayLeaf 118 7 := (decodeReplayLeaf 16 771636852515969428483714378997973053948729142389242106667309608575509496099036188863902632450244871021969087187109764065841882179384861159882813682474299966232103531595539720943990662688209143572920120315821439464803990390030699997732400502309124 (-520770059342719552479/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p10_0_25 : ReplayLeaf 118 7 := (decodeReplayLeaf 16 791509489045805082560357707619549934037489877545152085458497981312192097568884163583944910948613436150144543702731760657347992552830185028419868050216043422732539505079279966870472138726192299257171873274269931023813459316207453714819456652443908 (-417913909485454159413/100000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p10_0_26 : ReplayLeaf 118 7 := (decodeReplayLeaf 16 73417965256352518276573141639489755145006488193230375434309161466618935246972615196142706202020512628634728262502255498962682394505159035153849608512727878862742744796488341194759576326507537920808750848007939870430461529646499976763903389630724 (-418280108655317786427/100000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p10_0_27 : ReplayLeaf 118 7 := (decodeReplayLeaf 11 795021337387385986689594647985832792254756763185029436542929226225626264058516882246525131658784160658236600790584373442858973853029337623991657346827367233008246620420 (-1677852501811551921/400000000000000000:ℚ) true)

private def tree_adv330B0Span2p10_0 : ChartTree 118 7 :=
  .split 1 true
    (.split 0 false
      (.split 1 false
        (.split 0 true
          (.leaf leaf_adv330B0Span2p10_0_0)
          (.leaf leaf_adv330B0Span2p10_0_1))
        (.split 0 true
          (.split 2 true
            (.split 2 false
              (.leaf leaf_adv330B0Span2p10_0_2)
              (.leaf leaf_adv330B0Span2p10_0_3))
            (.leaf leaf_adv330B0Span2p10_0_4))
          (.leaf leaf_adv330B0Span2p10_0_5)))
      (.split 0 true
        (.split 1 false
          (.split 2 true
            (.split 2 false
              (.leaf leaf_adv330B0Span2p10_0_6)
              (.leaf leaf_adv330B0Span2p10_0_7))
            (.leaf leaf_adv330B0Span2p10_0_8))
          (.leaf leaf_adv330B0Span2p10_0_9))
        (.split 1 false
          (.leaf leaf_adv330B0Span2p10_0_10)
          (.split 2 true
            (.split 2 false
              (.leaf leaf_adv330B0Span2p10_0_11)
              (.leaf leaf_adv330B0Span2p10_0_12))
            (.leaf leaf_adv330B0Span2p10_0_13)))))
    (.split 0 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_adv330B0Span2p10_0_14)
          (.leaf leaf_adv330B0Span2p10_0_15))
        (.split 0 false
          (.leaf leaf_adv330B0Span2p10_0_16)
          (.split 2 true
            (.split 2 false
              (.leaf leaf_adv330B0Span2p10_0_17)
              (.leaf leaf_adv330B0Span2p10_0_18))
            (.leaf leaf_adv330B0Span2p10_0_19))))
      (.split 1 false
        (.split 0 false
          (.leaf leaf_adv330B0Span2p10_0_20)
          (.leaf leaf_adv330B0Span2p10_0_21))
        (.split 0 false
          (.leaf leaf_adv330B0Span2p10_0_22)
          (.split 2 true
            (.split 2 false
              (.split 1 false
                (.leaf leaf_adv330B0Span2p10_0_23)
                (.leaf leaf_adv330B0Span2p10_0_24))
              (.split 1 false
                (.leaf leaf_adv330B0Span2p10_0_25)
                (.leaf leaf_adv330B0Span2p10_0_26)))
            (.leaf leaf_adv330B0Span2p10_0_27)))))

private theorem support_adv330B0Span2p10_0 : ∀ j, ((model_adv330B0Span2p10_0.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p10_0_0_valid : leaf_adv330B0Span2p10_0_0.Valid model_adv330B0Span2p10_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p10_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false) leaf_adv330B0Span2p10_0_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p10_0_1_valid : leaf_adv330B0Span2p10_0_1.Valid model_adv330B0Span2p10_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p10_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true true) leaf_adv330B0Span2p10_0_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p10_0_2_valid : leaf_adv330B0Span2p10_0_2.Valid model_adv330B0Span2p10_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p10_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 2 false false) leaf_adv330B0Span2p10_0_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p10_0_3_valid : leaf_adv330B0Span2p10_0_3.Valid model_adv330B0Span2p10_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p10_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 2 false true) leaf_adv330B0Span2p10_0_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p10_0_4_valid : leaf_adv330B0Span2p10_0_4.Valid model_adv330B0Span2p10_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p10_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 0 true false).bisect 2 true true) leaf_adv330B0Span2p10_0_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p10_0_5_valid : leaf_adv330B0Span2p10_0_5.Valid model_adv330B0Span2p10_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p10_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 0 true true) leaf_adv330B0Span2p10_0_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p10_0_6_valid : leaf_adv330B0Span2p10_0_6.Valid model_adv330B0Span2p10_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p10_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false) leaf_adv330B0Span2p10_0_6 (by decide +kernel)
private theorem leaf_adv330B0Span2p10_0_7_valid : leaf_adv330B0Span2p10_0_7.Valid model_adv330B0Span2p10_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p10_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 2 false true) leaf_adv330B0Span2p10_0_7 (by decide +kernel)
private theorem leaf_adv330B0Span2p10_0_8_valid : leaf_adv330B0Span2p10_0_8.Valid model_adv330B0Span2p10_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 0 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p10_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 0 true false).bisect 1 false false).bisect 2 true true) leaf_adv330B0Span2p10_0_8 (by decide +kernel)
private theorem leaf_adv330B0Span2p10_0_9_valid : leaf_adv330B0Span2p10_0_9.Valid model_adv330B0Span2p10_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p10_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 0 true false).bisect 1 false true) leaf_adv330B0Span2p10_0_9 (by decide +kernel)
private theorem leaf_adv330B0Span2p10_0_10_valid : leaf_adv330B0Span2p10_0_10.Valid model_adv330B0Span2p10_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p10_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 1 false false) leaf_adv330B0Span2p10_0_10 (by decide +kernel)
private theorem leaf_adv330B0Span2p10_0_11_valid : leaf_adv330B0Span2p10_0_11.Valid model_adv330B0Span2p10_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p10_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 2 false false) leaf_adv330B0Span2p10_0_11 (by decide +kernel)
private theorem leaf_adv330B0Span2p10_0_12_valid : leaf_adv330B0Span2p10_0_12.Valid model_adv330B0Span2p10_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p10_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 2 false true) leaf_adv330B0Span2p10_0_12 (by decide +kernel)
private theorem leaf_adv330B0Span2p10_0_13_valid : leaf_adv330B0Span2p10_0_13.Valid model_adv330B0Span2p10_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p10_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 1 false true).bisect 2 true true) leaf_adv330B0Span2p10_0_13 (by decide +kernel)
private theorem leaf_adv330B0Span2p10_0_14_valid : leaf_adv330B0Span2p10_0_14.Valid model_adv330B0Span2p10_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p10_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_adv330B0Span2p10_0_14 (by decide +kernel)
private theorem leaf_adv330B0Span2p10_0_15_valid : leaf_adv330B0Span2p10_0_15.Valid model_adv330B0Span2p10_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p10_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_adv330B0Span2p10_0_15 (by decide +kernel)
private theorem leaf_adv330B0Span2p10_0_16_valid : leaf_adv330B0Span2p10_0_16.Valid model_adv330B0Span2p10_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p10_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_adv330B0Span2p10_0_16 (by decide +kernel)
private theorem leaf_adv330B0Span2p10_0_17_valid : leaf_adv330B0Span2p10_0_17.Valid model_adv330B0Span2p10_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p10_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false false) leaf_adv330B0Span2p10_0_17 (by decide +kernel)
private theorem leaf_adv330B0Span2p10_0_18_valid : leaf_adv330B0Span2p10_0_18.Valid model_adv330B0Span2p10_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p10_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false true) leaf_adv330B0Span2p10_0_18 (by decide +kernel)
private theorem leaf_adv330B0Span2p10_0_19_valid : leaf_adv330B0Span2p10_0_19.Valid model_adv330B0Span2p10_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p10_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true true) leaf_adv330B0Span2p10_0_19 (by decide +kernel)
private theorem leaf_adv330B0Span2p10_0_20_valid : leaf_adv330B0Span2p10_0_20.Valid model_adv330B0Span2p10_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p10_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 1 false false).bisect 0 false false) leaf_adv330B0Span2p10_0_20 (by decide +kernel)
private theorem leaf_adv330B0Span2p10_0_21_valid : leaf_adv330B0Span2p10_0_21.Valid model_adv330B0Span2p10_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p10_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 1 false false).bisect 0 false true) leaf_adv330B0Span2p10_0_21 (by decide +kernel)
private theorem leaf_adv330B0Span2p10_0_22_valid : leaf_adv330B0Span2p10_0_22.Valid model_adv330B0Span2p10_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p10_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 1 false true).bisect 0 false false) leaf_adv330B0Span2p10_0_22 (by decide +kernel)
private theorem leaf_adv330B0Span2p10_0_23_valid : leaf_adv330B0Span2p10_0_23.Valid model_adv330B0Span2p10_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p10_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false false) leaf_adv330B0Span2p10_0_23 (by decide +kernel)
private theorem leaf_adv330B0Span2p10_0_24_valid : leaf_adv330B0Span2p10_0_24.Valid model_adv330B0Span2p10_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p10_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false true) leaf_adv330B0Span2p10_0_24 (by decide +kernel)
private theorem leaf_adv330B0Span2p10_0_25_valid : leaf_adv330B0Span2p10_0_25.Valid model_adv330B0Span2p10_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p10_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false true).bisect 1 false false) leaf_adv330B0Span2p10_0_25 (by decide +kernel)
private theorem leaf_adv330B0Span2p10_0_26_valid : leaf_adv330B0Span2p10_0_26.Valid model_adv330B0Span2p10_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p10_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false true).bisect 1 false true) leaf_adv330B0Span2p10_0_26 (by decide +kernel)
private theorem leaf_adv330B0Span2p10_0_27_valid : leaf_adv330B0Span2p10_0_27.Valid model_adv330B0Span2p10_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 1 false true).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p10_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 1 false true).bisect 0 false true).bisect 2 true true) leaf_adv330B0Span2p10_0_27 (by decide +kernel)

private theorem valid_adv330B0Span2p10_0 : tree_adv330B0Span2p10_0.Valid model_adv330B0Span2p10_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv330B0Span2p10_0_0_valid,leaf_adv330B0Span2p10_0_1_valid⟩,⟨⟨⟨leaf_adv330B0Span2p10_0_2_valid,leaf_adv330B0Span2p10_0_3_valid⟩,leaf_adv330B0Span2p10_0_4_valid⟩,leaf_adv330B0Span2p10_0_5_valid⟩⟩,⟨⟨⟨⟨leaf_adv330B0Span2p10_0_6_valid,leaf_adv330B0Span2p10_0_7_valid⟩,leaf_adv330B0Span2p10_0_8_valid⟩,leaf_adv330B0Span2p10_0_9_valid⟩,⟨leaf_adv330B0Span2p10_0_10_valid,⟨⟨leaf_adv330B0Span2p10_0_11_valid,leaf_adv330B0Span2p10_0_12_valid⟩,leaf_adv330B0Span2p10_0_13_valid⟩⟩⟩⟩,⟨⟨⟨leaf_adv330B0Span2p10_0_14_valid,leaf_adv330B0Span2p10_0_15_valid⟩,⟨leaf_adv330B0Span2p10_0_16_valid,⟨⟨leaf_adv330B0Span2p10_0_17_valid,leaf_adv330B0Span2p10_0_18_valid⟩,leaf_adv330B0Span2p10_0_19_valid⟩⟩⟩,⟨⟨leaf_adv330B0Span2p10_0_20_valid,leaf_adv330B0Span2p10_0_21_valid⟩,⟨leaf_adv330B0Span2p10_0_22_valid,⟨⟨⟨leaf_adv330B0Span2p10_0_23_valid,leaf_adv330B0Span2p10_0_24_valid⟩,⟨leaf_adv330B0Span2p10_0_25_valid,leaf_adv330B0Span2p10_0_26_valid⟩⟩,leaf_adv330B0Span2p10_0_27_valid⟩⟩⟩⟩⟩

theorem middlePrimal_replay_adv330B0Span2p10_0 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,true,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p10_0.orders model_adv330B0Span2p10_0.signs := by
    simpa only [model_adv330B0Span2p10_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p10_0.orders model_adv330B0Span2p10_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p10_0.orders model_adv330B0Span2p10_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p10_0.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p10_0_0_valid
    · exact cap_adv330B0Span2p10_0_1_valid
    · exact cap_adv330B0Span2p10_0_2_valid
    · exact cap_adv330B0Span2p10_0_3_valid
    · exact cap_adv330B0Span2p10_0_4_valid
    · exact cap_adv330B0Span2p10_0_5_valid
    · exact cap_adv330B0Span2p10_0_6_valid
  have hExtra : model_adv330B0Span2p10_0.extra.eval (chartPoint p X)≤model_adv330B0Span2p10_0.extra.bound := by
    simp only [model_adv330B0Span2p10_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p10_0.signs i (model_adv330B0Span2p10_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p10_0 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p10_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p10_0 valid_adv330B0Span2p10_0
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
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![1,2,0]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![false,true,false]]]
    OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B0Span2p10_0 p ha hb X h

#print axioms solution
