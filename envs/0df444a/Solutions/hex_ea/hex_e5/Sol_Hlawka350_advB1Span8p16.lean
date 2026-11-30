-- Prove2me | solution 1 for Hlawka350.advB1Span8p16
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:11:40.690606+00:00
-- url     : https://prove2.me/submissions/e2555110-6392-40bb-bd66-5924613aa315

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
private def cap_adv350B1Span8_32_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(400000000543/400000000000:ℚ),(4669327/100000000:ℚ),(4669327/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_32_0_valid : cap_adv350B1Span8_32_0.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_32_0) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_32_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(400000000543/400000000000:ℚ),(4669327/100000000:ℚ),(819191/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_32_1_valid : cap_adv350B1Span8_32_1.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_32_1) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2277912577/312500000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(2277912577/312500000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_32_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4903746592293/5000000000000:ℚ),(4645997/100000000:ℚ),(1064933/12500000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_32_2_valid : cap_adv350B1Span8_32_2.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_32_2) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(2277912577/312500000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(2277912577/312500000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_32_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4155375536371/5000000000000:ℚ),(4412459/100000000:ℚ),(19227153/50000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_32_3_valid : cap_adv350B1Span8_32_3.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_32_3) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_32_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(400000000543/400000000000:ℚ),(4669327/100000000:ℚ),(21561817/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_32_4_valid : cap_adv350B1Span8_32_4.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_32_4) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_32_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4155375536371/5000000000000:ℚ),(19227153/50000000:ℚ),(4412459/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_32_5_valid : cap_adv350B1Span8_32_5.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_32_5) (p:=(71/20:ℚ)) (caps:=![⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_32_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(166215021421/200000000000:ℚ),(4133411/20000000:ℚ),(19227153/50000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_32_6_valid : cap_adv350B1Span8_32_6.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_32_6) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_32_7 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(21561817/100000000:ℚ),(21561817/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_32_7_valid : cap_adv350B1Span8_32_7.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_32_7) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_32_8 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(166215021421/200000000000:ℚ),(19227153/50000000:ℚ),(4133411/20000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_32_8_valid : cap_adv350B1Span8_32_8.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_32_8) (p:=(71/20:ℚ)) (caps:=![⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B1Span8_32 : ChartReplay 64 40 9 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB1Span8N64 (by decide) (18/13:ℚ) 614117336106941416799259811297114802846974371180308837038091007524892211849139007837250499588117738630493776738725860588890981256041569364461722562687802567203760383255133883879823911232178571924937764637813121538116219544010060036979622230897339177139578559990160007757141817477728336612168059668337325495245540260310855156608369239537511194685338973424096843412453404270530512811368572947207889567582839409897852626536770792687750218638818194848725170974248585316528320763483182002593802660547162670158828848906353331006021666679096352878242225121615928897545376440278746363557284520528065435167097635237093124716559122360656115838592236035062046684348786405499585474433388848287753683048437253642265473658953326769940156565811004246275036344482060397157184421049402302862518406407571406309450259330623198153588692964370452072244055896742283354314594516644748994212046716958378352829132165004321987497587214126353735837060066455993990325645545004620396650383173676719891929291973680367247206457734824832250471438153636016136426359714 j.val
  caps := ![cap_adv350B1Span8_32_0,cap_adv350B1Span8_32_1,cap_adv350B1Span8_32_2,cap_adv350B1Span8_32_3,cap_adv350B1Span8_32_4,cap_adv350B1Span8_32_5,cap_adv350B1Span8_32_6,cap_adv350B1Span8_32_7,cap_adv350B1Span8_32_8]
  extra := asRow 0 0

private def leaf_adv350B1Span8_32_0 : ReplayLeaf 40 9 := (decodeReplayLeaf 16 4123671879476991201991095225211179915645782130242248675122870412641022647513908740526487703898468099399609058642516075891547194311566685364302308612680577343797420955996498431717203852476796777331802298262698122851972636109555967292194241701314816 (-47495099582922321/10000000000000000:ℚ) true)
private def leaf_adv350B1Span8_32_1 : ReplayLeaf 40 9 := (decodeReplayLeaf 16 4058024938775181683547242164463449004371858464408692797171872341825272530909727404271787473159948151875216120273381145427297145351378045394982733828486069318961396441086993376475932638324680126671689000992213347749824340381269775456769264157704322 (-467389991046213291/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_32_2 : ReplayLeaf 40 9 := (decodeReplayLeaf 16 3762830741672747021960034809914470160411630609855794700154268935940618141983452372633360176397307685025356520400757198530112245915733141345269752552848284651932501027056568830245744034518373015680389522695687560011460497158560753859146495393493122 (-86678098852676421/20000000000000000:ℚ) true)
private def leaf_adv350B1Span8_32_3 : ReplayLeaf 40 9 := (decodeReplayLeaf 16 3982984979726611284718009616210536292557219555847359846915613337447983450996151751051422072482608437096287267503454638453796819796014653566769024663787311784860642845749267693255076744576249965155369074969522216464417228324055463615657942273282308 (-143358481124231215503/31250000000000000000:ℚ) true)
private def leaf_adv350B1Span8_32_4 : ReplayLeaf 40 9 := (decodeReplayLeaf 16 3961668483649674604277793340008914721479456550358176910174817264693569758692407198934017055042773336375574755157931374264414393823738808146222169275867377519881872550388975219859452799955696081983160930707491591247001553963310754199497659514884356 (-2281459886772067029753/500000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_32_5 : ReplayLeaf 40 9 := (decodeReplayLeaf 16 4121525664425271453072553983023735436845348278765538139701773518040259760048878952224971447810113788238396227399728051284124981954363348892109754674643788313686580702460824131211236491239572788998283708105699283368403714207224563304934055042187524 (-474703793440568037/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_32_6 : ReplayLeaf 40 9 := (decodeReplayLeaf 16 4117954708274081246811901366220058642844966763174895445768206056354127255965423902058544030895441951446427204442320806761333843379686496333978445421536839950353347230195167362419845325839814065633498255644121531439138854861272840601154961035854088 (-474292508770278699/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_32_7 : ReplayLeaf 40 9 := (decodeReplayLeaf 16 4087713022784873274486137122779571535685204083983786414283888530577786857950664510925267557104487340459917577605820942574752342540872609568169512394990020377770103994631297378062318493108499494051257619660375022990456324264530708778672988457009415 (-147127925574134979543/31250000000000000000:ℚ) true)

private def tree_adv350B1Span8_32 : ChartTree 40 9 :=
  .split 2 true
    (.split 0 false
      (.split 2 false
        (.split 1 true
          (.split 1 false
            (.split 0 true
              (.split 2 true
                (.leaf leaf_adv350B1Span8_32_0)
                (.leaf leaf_adv350B1Span8_32_1))
              (.leaf leaf_adv350B1Span8_32_2))
            (.leaf leaf_adv350B1Span8_32_3))
          (.leaf leaf_adv350B1Span8_32_4))
        (.leaf leaf_adv350B1Span8_32_5))
      (.leaf leaf_adv350B1Span8_32_6))
    (.leaf leaf_adv350B1Span8_32_7)

private theorem support_adv350B1Span8_32 : ∀ j, ((model_adv350B1Span8_32.support j).witness).Valid supportGridAdverse375BLowerB1Span8N64 (18/13:ℚ) := by
  decide +kernel

private theorem leaf_adv350B1Span8_32_0_valid : leaf_adv350B1Span8_32_0.Valid model_adv350B1Span8_32 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_32) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false) leaf_adv350B1Span8_32_0 (by decide +kernel)
private theorem leaf_adv350B1Span8_32_1_valid : leaf_adv350B1Span8_32_1.Valid model_adv350B1Span8_32 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_32) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true true) leaf_adv350B1Span8_32_1 (by decide +kernel)
private theorem leaf_adv350B1Span8_32_2_valid : leaf_adv350B1Span8_32_2.Valid model_adv350B1Span8_32 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_32) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true true) leaf_adv350B1Span8_32_2 (by decide +kernel)
private theorem leaf_adv350B1Span8_32_3_valid : leaf_adv350B1Span8_32_3.Valid model_adv350B1Span8_32 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_32) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false true) leaf_adv350B1Span8_32_3 (by decide +kernel)
private theorem leaf_adv350B1Span8_32_4_valid : leaf_adv350B1Span8_32_4.Valid model_adv350B1Span8_32 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_32) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_adv350B1Span8_32_4 (by decide +kernel)
private theorem leaf_adv350B1Span8_32_5_valid : leaf_adv350B1Span8_32_5.Valid model_adv350B1Span8_32 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_32) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false true) leaf_adv350B1Span8_32_5 (by decide +kernel)
private theorem leaf_adv350B1Span8_32_6_valid : leaf_adv350B1Span8_32_6.Valid model_adv350B1Span8_32 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_32) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true) leaf_adv350B1Span8_32_6 (by decide +kernel)
private theorem leaf_adv350B1Span8_32_7_valid : leaf_adv350B1Span8_32_7.Valid model_adv350B1Span8_32 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_32) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv350B1Span8_32_7 (by decide +kernel)

private theorem valid_adv350B1Span8_32 : tree_adv350B1Span8_32.Valid model_adv350B1Span8_32 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_adv350B1Span8_32_0_valid,leaf_adv350B1Span8_32_1_valid⟩,leaf_adv350B1Span8_32_2_valid⟩,leaf_adv350B1Span8_32_3_valid⟩,leaf_adv350B1Span8_32_4_valid⟩,leaf_adv350B1Span8_32_5_valid⟩,leaf_adv350B1Span8_32_6_valid⟩,leaf_adv350B1Span8_32_7_valid⟩

theorem middlePrimal_replay_adv350B1Span8_32 (p : ℝ) (hpa : (71/20 : ℝ)≤p) (hpb : p≤(18/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B1Span8_32.orders model_adv350B1Span8_32.signs := by
    simpa only [model_adv350B1Span8_32,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B1Span8_32.orders model_adv350B1Span8_32.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B1Span8_32.orders model_adv350B1Span8_32.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B1Span8_32.caps j).Valid (71/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B1Span8_32_0_valid
    · exact cap_adv350B1Span8_32_1_valid
    · exact cap_adv350B1Span8_32_2_valid
    · exact cap_adv350B1Span8_32_3_valid
    · exact cap_adv350B1Span8_32_4_valid
    · exact cap_adv350B1Span8_32_5_valid
    · exact cap_adv350B1Span8_32_6_valid
    · exact cap_adv350B1Span8_32_7_valid
    · exact cap_adv350B1Span8_32_8_valid
  have hExtra : model_adv350B1Span8_32.extra.eval (chartPoint p X)≤model_adv350B1Span8_32.extra.bound := by
    simp only [model_adv350B1Span8_32,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B1Span8_32.signs i (model_adv350B1Span8_32.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B1Span8_32 p (71/20 : ℝ) (18/5:ℚ) (18/13:ℚ) supportGridAdverse375BLowerB1Span8N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB1Span8N64,support_adv350B1Span8_32,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B1Span8_32 valid_adv350B1Span8_32
private def model_adv350B1Span8_33 : ChartReplay 64 18 4 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB1Span8N64 (by decide) (18/13:ℚ) 5053789707228904454325627967494945208495115249866785178472393519263012412291849216427886712654176155704022788873556736831520479442027322969389865096830327781397090170120447648052981771069041688709203791852841432181717171571235018184186832303401346568209231616847805186668309462664784293967812172989915528321198171405084480067996702110236279802776521074354921620225586441620166813973138304246524412785653009815949802490081150204662367997795457472869935151853929280897 j.val
  caps := ![cap_adv350B1Span8_32_0,cap_adv350B1Span8_32_5,cap_adv350B1Span8_32_7,cap_adv350B1Span8_32_6]
  extra := asRow 0 0

private def leaf_adv350B1Span8_33_0 : ReplayLeaf 18 4 := (decodeReplayLeaf 16 4125841354438432823540523003649865610930433172599556297331756335415079429072604536406849101714673117924567812160831037183798014570863708297875160299281425373731118507155468915749245963340365532440611996030897897633799624948054211142987539905187974 (-237600431868685959/50000000000000000:ℚ) true)
private def leaf_adv350B1Span8_33_1 : ReplayLeaf 18 4 := (decodeReplayLeaf 16 3949322863302649083991245385679621187599369988433106175016153942603497990442431871227505693574877303293178136657959638463453814258598200000230508442045807118180682104794332698230023249621714133307209752689245784813091898228126940256147895128289412 (-71073444955147392057/15625000000000000000:ℚ) true)
private def leaf_adv350B1Span8_33_2 : ReplayLeaf 18 4 := (decodeReplayLeaf 16 3885778430901705806735580590737636827054672911712415707850395588465690180521842910480280535947741213849841436316781077087758078314546452012377194839727996178753959011106040174630326968241304590162871306383001970685466840725091622411545120244101254 (-223775601804057651/50000000000000000:ℚ) true)

private def tree_adv350B1Span8_33 : ChartTree 18 4 :=
  .split 1 true
    (.split 1 false
      (.leaf leaf_adv350B1Span8_33_0)
      (.leaf leaf_adv350B1Span8_33_1))
    (.leaf leaf_adv350B1Span8_33_2)

private theorem support_adv350B1Span8_33 : ∀ j, ((model_adv350B1Span8_33.support j).witness).Valid supportGridAdverse375BLowerB1Span8N64 (18/13:ℚ) := by
  decide +kernel

private theorem leaf_adv350B1Span8_33_0_valid : leaf_adv350B1Span8_33_0.Valid model_adv350B1Span8_33 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_33) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) leaf_adv350B1Span8_33_0 (by decide +kernel)
private theorem leaf_adv350B1Span8_33_1_valid : leaf_adv350B1Span8_33_1.Valid model_adv350B1Span8_33 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_33) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_adv350B1Span8_33_1 (by decide +kernel)
private theorem leaf_adv350B1Span8_33_2_valid : leaf_adv350B1Span8_33_2.Valid model_adv350B1Span8_33 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_33) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B1Span8_33_2 (by decide +kernel)

private theorem valid_adv350B1Span8_33 : tree_adv350B1Span8_33.Valid model_adv350B1Span8_33 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv350B1Span8_33_0_valid,leaf_adv350B1Span8_33_1_valid⟩,leaf_adv350B1Span8_33_2_valid⟩

theorem middlePrimal_replay_adv350B1Span8_33 (p : ℝ) (hpa : (71/20 : ℝ)≤p) (hpb : p≤(18/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B1Span8_33.orders model_adv350B1Span8_33.signs := by
    simpa only [model_adv350B1Span8_33,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B1Span8_33.orders model_adv350B1Span8_33.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B1Span8_33.orders model_adv350B1Span8_33.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B1Span8_33.caps j).Valid (71/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B1Span8_32_0_valid
    · exact cap_adv350B1Span8_32_5_valid
    · exact cap_adv350B1Span8_32_7_valid
    · exact cap_adv350B1Span8_32_6_valid
  have hExtra : model_adv350B1Span8_33.extra.eval (chartPoint p X)≤model_adv350B1Span8_33.extra.bound := by
    simp only [model_adv350B1Span8_33,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B1Span8_33.signs i (model_adv350B1Span8_33.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B1Span8_33 p (71/20 : ℝ) (18/5:ℚ) (18/13:ℚ) supportGridAdverse375BLowerB1Span8N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB1Span8N64,support_adv350B1Span8_33,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B1Span8_33 valid_adv350B1Span8_33
private def model_adv350B1Span8_34 : ChartReplay 64 22 5 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB1Span8N64 (by decide) (18/13:ℚ) 188060242468327788351927927110960706405856931191111087724544622638769630672061292336691390728141400117022580501958573176012619684836727990684459278552006384684125901141197463115057965084491215524742588096456434612464996171679144885472917484210331893822351901698948540811177681573126375160761793017437432332323199302563815652087019844063677071673908372392833653097845349367436781049121981836361657007952219496362487848600581421807623176105829736632983873766657871756940099250164349789152579106960558395612627097599301483655769768645401482982392977905493957942727481519915 j.val
  caps := ![cap_adv350B1Span8_32_4,cap_adv350B1Span8_32_0,cap_adv350B1Span8_32_8,cap_adv350B1Span8_32_5,cap_adv350B1Span8_32_6]
  extra := asRow 0 0

private def leaf_adv350B1Span8_34_0 : ReplayLeaf 22 5 := (decodeReplayLeaf 16 4122078823106955135254426104796348947801478229566631773777135092196652969780899707794094623519429819468589739007825304077774096368243033013445237653142123320858186282870346634583828905124545346695307770714315002201499400812830922956774061830668544 (-94953501745028391/20000000000000000:ℚ) true)
private def leaf_adv350B1Span8_34_1 : ReplayLeaf 22 5 := (decodeReplayLeaf 16 3782625159267653083709165273023539942067053633985536767177631251793060969855884178038401120501545124773898690197841276870968249057237719677786596742832112651044255624961371784844935288180723036266925433054146438883324897190066879519356680833446016 (-435670353467700387/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_34_2 : ReplayLeaf 22 5 := (decodeReplayLeaf 16 3755796429243891896544963548415943888404656123989961690461594654468212676741544870142277263732701890255011259650949223531596549216223953464857251570197259027705076626972017402699399857428040649546297599923004675555616985190266978630763465201541248 (-1081450767634156496823/250000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_34_3 : ReplayLeaf 22 5 := (decodeReplayLeaf 16 3969956903730538114729548940071959632259065050974979253460041290409050821699461252814405388773279454288046579432279163862673532287954655501658866929437082072636292193322451537834163342638481328103335396756026350305336903419329092761241561021943940 (-14288956518307491/3125000000000000:ℚ) true)
private def leaf_adv350B1Span8_34_4 : ReplayLeaf 22 5 := (decodeReplayLeaf 16 3797344202048813789706672428633505310661794411437131870881562683369762791903565252572104853299380369652413384973739603738922028169486171106114013339753345908265149512646897396890129661331226515821799718024323509756871976728413757371514982473711750 (-273353532081448332741/62500000000000000000:ℚ) true)

private def tree_adv350B1Span8_34 : ChartTree 22 5 :=
  .split 1 true
    (.split 1 false
      (.split 0 false
        (.split 2 false
          (.leaf leaf_adv350B1Span8_34_0)
          (.leaf leaf_adv350B1Span8_34_1))
        (.leaf leaf_adv350B1Span8_34_2))
      (.leaf leaf_adv350B1Span8_34_3))
    (.leaf leaf_adv350B1Span8_34_4)

private theorem support_adv350B1Span8_34 : ∀ j, ((model_adv350B1Span8_34.support j).witness).Valid supportGridAdverse375BLowerB1Span8N64 (18/13:ℚ) := by
  decide +kernel

private theorem leaf_adv350B1Span8_34_0_valid : leaf_adv350B1Span8_34_0.Valid model_adv350B1Span8_34 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_34) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false) leaf_adv350B1Span8_34_0 (by decide +kernel)
private theorem leaf_adv350B1Span8_34_1_valid : leaf_adv350B1Span8_34_1.Valid model_adv350B1Span8_34 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_34) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) leaf_adv350B1Span8_34_1 (by decide +kernel)
private theorem leaf_adv350B1Span8_34_2_valid : leaf_adv350B1Span8_34_2.Valid model_adv350B1Span8_34 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_34) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 false true) leaf_adv350B1Span8_34_2 (by decide +kernel)
private theorem leaf_adv350B1Span8_34_3_valid : leaf_adv350B1Span8_34_3.Valid model_adv350B1Span8_34 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_34) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_adv350B1Span8_34_3 (by decide +kernel)
private theorem leaf_adv350B1Span8_34_4_valid : leaf_adv350B1Span8_34_4.Valid model_adv350B1Span8_34 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_34) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B1Span8_34_4 (by decide +kernel)

private theorem valid_adv350B1Span8_34 : tree_adv350B1Span8_34.Valid model_adv350B1Span8_34 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350B1Span8_34_0_valid,leaf_adv350B1Span8_34_1_valid⟩,leaf_adv350B1Span8_34_2_valid⟩,leaf_adv350B1Span8_34_3_valid⟩,leaf_adv350B1Span8_34_4_valid⟩

theorem middlePrimal_replay_adv350B1Span8_34 (p : ℝ) (hpa : (71/20 : ℝ)≤p) (hpb : p≤(18/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B1Span8_34.orders model_adv350B1Span8_34.signs := by
    simpa only [model_adv350B1Span8_34,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B1Span8_34.orders model_adv350B1Span8_34.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B1Span8_34.orders model_adv350B1Span8_34.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B1Span8_34.caps j).Valid (71/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B1Span8_32_4_valid
    · exact cap_adv350B1Span8_32_0_valid
    · exact cap_adv350B1Span8_32_8_valid
    · exact cap_adv350B1Span8_32_5_valid
    · exact cap_adv350B1Span8_32_6_valid
  have hExtra : model_adv350B1Span8_34.extra.eval (chartPoint p X)≤model_adv350B1Span8_34.extra.bound := by
    simp only [model_adv350B1Span8_34,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B1Span8_34.signs i (model_adv350B1Span8_34.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B1Span8_34 p (71/20 : ℝ) (18/5:ℚ) (18/13:ℚ) supportGridAdverse375BLowerB1Span8N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB1Span8N64,support_adv350B1Span8_34,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B1Span8_34 valid_adv350B1Span8_34
private def cap_adv350B1Span8_35_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(400000000543/400000000000:ℚ),(21561817/100000000:ℚ),(4669327/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_35_4_valid : cap_adv350B1Span8_35_4.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_35_4) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B1Span8_35 : ChartReplay 64 35 5 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB1Span8N64 (by decide) (18/13:ℚ) 338230218319507693707664356717779520434635036419792924488421034571240476491029384346028755246749189162335193262515483315382965468675736875832651325662868723135866275724390425366444335914745119967514697077395281551290362195070850536578817317615888333868149331593420840908026815265300559813718286887686314486238311458842888521044965397337740970918677779336427480123883322796715364584346881698962235271888111634276396590915655354847843542869345901001904555669002699786556253046221833246269593852467293590761988313874834779905630373437981611495458865514185809335114841812859625229819662107001514361096908343258674546984915053299379782004080429517910868190179280737829172756826753133947178368144151430541618598863635920159789062216567478707971603605536685954193061335579079566087232523188582741895463232235162478380924845594708183441356948408141864480850153497958659601638048948573387304793871943831463279742265 j.val
  caps := ![cap_adv350B1Span8_32_0,cap_adv350B1Span8_32_5,cap_adv350B1Span8_32_6,cap_adv350B1Span8_32_7,cap_adv350B1Span8_35_4]
  extra := asRow 0 0

private def leaf_adv350B1Span8_35_0 : ReplayLeaf 35 5 := (decodeReplayLeaf 16 4126088409582557357985890725610855720516319609755669138513517293851575357592946756324781737279830805622984328835857019124417752711230475917335066018876068564542240549236728427448673150230324488009690903359971723327605760018820525681059761538945152 (-1188073312167777/250000000000000:ℚ) true)
private def leaf_adv350B1Span8_35_1 : ReplayLeaf 35 5 := (decodeReplayLeaf 16 3873380221800227060646992640701242230529571401371998343893814389384135979903734784122352972512950032522568226565472622948240691490906074100762819834092248034993689834933341954282590477711099557406531097180160519081405773882175063990318865268039808 (-111530804953294017/25000000000000000:ℚ) true)
private def leaf_adv350B1Span8_35_2 : ReplayLeaf 35 5 := (decodeReplayLeaf 16 3450002537604727900538672297227921508366913498234098887761190558991818243339010689769937030323250835030552177712602053055426609419156528477772135709931045960263195119775393364965763269608095865919338843402188537582369106954587838205115134940180610 (-7947199501064979/2000000000000000:ℚ) true)
private def leaf_adv350B1Span8_35_3 : ReplayLeaf 35 5 := (decodeReplayLeaf 16 3995355787456280053687446387595546198099660596948680160823937765410736081468553311491774800747413906437827887038361285835702534650212045085523340889858136607980340460076476168695702286351959127751501701317688827199167343262890192295704177560526978 (-23008598555611341/5000000000000000:ℚ) true)
private def leaf_adv350B1Span8_35_4 : ReplayLeaf 35 5 := (decodeReplayLeaf 16 3965421924602101491763446879990929888628603752477702425302142672460811312225878438101077843912190488860174412860396590935017165077487857810443206830889768078923333302166676168197783337950224534547564852635137833546577658032768087835430068521488512 (-93350245969081658697/20000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_35_5 : ReplayLeaf 35 5 := (decodeReplayLeaf 16 4020938979268454957238023844422472865291895593173570926051262479812941869861351293617570087290870998093904346918669731173566497233344710049285846282753674372985258049414198224669909051652865124184429430686051532862558671729172731766521043058974850 (-231559275879327927/50000000000000000:ℚ) true)
private def leaf_adv350B1Span8_35_6 : ReplayLeaf 35 5 := (decodeReplayLeaf 16 4087401761954900717174010462144834682345414471280473306103490913186369452344254358278786224452050786499345950062553406876441559399137717204203926941774147678223675565867839514728379820552614146671058609039700475445971280656494381842369661092262018 (-235386758814301041/50000000000000000:ℚ) true)

private def tree_adv350B1Span8_35 : ChartTree 35 5 :=
  .split 1 true
    (.split 2 true
      (.split 1 false
        (.split 2 false
          (.split 0 true
            (.split 0 false
              (.leaf leaf_adv350B1Span8_35_0)
              (.leaf leaf_adv350B1Span8_35_1))
            (.leaf leaf_adv350B1Span8_35_2))
          (.leaf leaf_adv350B1Span8_35_3))
        (.leaf leaf_adv350B1Span8_35_4))
      (.leaf leaf_adv350B1Span8_35_5))
    (.leaf leaf_adv350B1Span8_35_6)

private theorem support_adv350B1Span8_35 : ∀ j, ((model_adv350B1Span8_35.support j).witness).Valid supportGridAdverse375BLowerB1Span8N64 (18/13:ℚ) := by
  decide +kernel

private theorem leaf_adv350B1Span8_35_0_valid : leaf_adv350B1Span8_35_0.Valid model_adv350B1Span8_35 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_35) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false) leaf_adv350B1Span8_35_0 (by decide +kernel)
private theorem leaf_adv350B1Span8_35_1_valid : leaf_adv350B1Span8_35_1.Valid model_adv350B1Span8_35 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_35) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true) leaf_adv350B1Span8_35_1 (by decide +kernel)
private theorem leaf_adv350B1Span8_35_2_valid : leaf_adv350B1Span8_35_2.Valid model_adv350B1Span8_35 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_35) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_adv350B1Span8_35_2 (by decide +kernel)
private theorem leaf_adv350B1Span8_35_3_valid : leaf_adv350B1Span8_35_3.Valid model_adv350B1Span8_35 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_35) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_adv350B1Span8_35_3 (by decide +kernel)
private theorem leaf_adv350B1Span8_35_4_valid : leaf_adv350B1Span8_35_4.Valid model_adv350B1Span8_35 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_35) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_adv350B1Span8_35_4 (by decide +kernel)
private theorem leaf_adv350B1Span8_35_5_valid : leaf_adv350B1Span8_35_5.Valid model_adv350B1Span8_35 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_35) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) leaf_adv350B1Span8_35_5 (by decide +kernel)
private theorem leaf_adv350B1Span8_35_6_valid : leaf_adv350B1Span8_35_6.Valid model_adv350B1Span8_35 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_35) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B1Span8_35_6 (by decide +kernel)

private theorem valid_adv350B1Span8_35 : tree_adv350B1Span8_35.Valid model_adv350B1Span8_35 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_adv350B1Span8_35_0_valid,leaf_adv350B1Span8_35_1_valid⟩,leaf_adv350B1Span8_35_2_valid⟩,leaf_adv350B1Span8_35_3_valid⟩,leaf_adv350B1Span8_35_4_valid⟩,leaf_adv350B1Span8_35_5_valid⟩,leaf_adv350B1Span8_35_6_valid⟩

theorem middlePrimal_replay_adv350B1Span8_35 (p : ℝ) (hpa : (71/20 : ℝ)≤p) (hpb : p≤(18/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B1Span8_35.orders model_adv350B1Span8_35.signs := by
    simpa only [model_adv350B1Span8_35,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B1Span8_35.orders model_adv350B1Span8_35.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B1Span8_35.orders model_adv350B1Span8_35.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B1Span8_35.caps j).Valid (71/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B1Span8_32_0_valid
    · exact cap_adv350B1Span8_32_5_valid
    · exact cap_adv350B1Span8_32_6_valid
    · exact cap_adv350B1Span8_32_7_valid
    · exact cap_adv350B1Span8_35_4_valid
  have hExtra : model_adv350B1Span8_35.extra.eval (chartPoint p X)≤model_adv350B1Span8_35.extra.bound := by
    simp only [model_adv350B1Span8_35,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B1Span8_35.signs i (model_adv350B1Span8_35.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B1Span8_35 p (71/20 : ℝ) (18/5:ℚ) (18/13:ℚ) supportGridAdverse375BLowerB1Span8N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB1Span8N64,support_adv350B1Span8_35,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B1Span8_35 valid_adv350B1Span8_35
private def cap_adv350B1Span8_36_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(819191/100000000:ℚ),(819191/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_36_1_valid : cap_adv350B1Span8_36_1.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_36_1) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2277912577/312500000000:ℚ)⟩,⟨(2277912577/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/312500000000:ℚ),(2277912577/312500000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_36_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9807493171543/10000000000000:ℚ),(814943/100000000:ℚ),(1064933/12500000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_36_2_valid : cap_adv350B1Span8_36_2.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_36_2) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(2277912577/312500000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(2277912577/312500000000:ℚ),(2277912577/312500000000:ℚ)⟩,⟨(2277912577/312500000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_36_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(400000000543/400000000000:ℚ),(819191/100000000:ℚ),(4669327/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_36_3_valid : cap_adv350B1Span8_36_3.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_36_3) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(2277912577/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/312500000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_36_4 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4903746592293/5000000000000:ℚ),(1064933/12500000:ℚ),(4645997/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_36_4_valid : cap_adv350B1Span8_36_4.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_36_4) (p:=(71/20:ℚ)) (caps:=![⟨(2277912577/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/312500000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_36_11 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3380962111371/5000000000000:ℚ),(36921651/100000000:ℚ),(36921651/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_36_11_valid : cap_adv350B1Span8_36_11.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_36_11) (p:=(71/20:ℚ)) (caps:=![⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B1Span8_36 : ChartReplay 64 103 12 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB1Span8N64 (by decide) (18/13:ℚ) 178925131183344811582632884986012261962082344729571710735002129973119765490493704283033697109491973519569863359033130934090823479492597389060286573070838553003814031057215580046860507368165179623558322437727126594436957891502025179021591085539234638014589031526921495445699942291015484602535058911019302562357605634170697592131205492020372683553045131628187590784192734968034466972746439632327754527084833761948933357979803513858090804853872575289077586845483078037953561931351061588003540089012177475790760925537722204212264374774888036796099156110260551267423787135628111701519837095785742376663609829000978856185732555301520569982094410930767069775522265292775526753105113142916756622208286744079677431618933702372153185276091007560212067749380523790768752114591673929544756593907904580535471555835820236970142683172374944049845315407994460320171154315167797015705411417827047511750886316375279540924290164451391423905829307907972359517247129250309545192789602080718277573548603555832873580254803833710780552708946204847316162894924160641883263496982517008387736927278516538903575448476319540637165785098553479873619006605184903481458568756724283724005415249479427813090816162931597962610346438390676254087657484451880121385965335379609493871040495202115600916718977794610780666324666985077763646723321939338279829969159199660730243433114138644707193121297385006120946148225369290243893443445543439612790670978504937225174926286203159299362511209156633862612715210947530717625649111263902560323733632455181230401759778752242471739456735812908070268463695487162978439667017313069264557560288899121519747614218600201312062231848526845606798965431034568595717891830436920039411439789972126851804812184787561558968461400006223205038622026593178557708434942124871351950707411492567207441099654149922699251036145546897461255741358331618587882267688086227929956031536162969305324316870750546482698788594063334441589143342123820208299245722255974096810768502361989987755598544829804786616933370186345355977276893725601786418086280763647720869124365669746018156059774634776054135359019764395360906410233525539167029336205211188355255237112454692368351194221488107986844708383322019213370083285978770856157677967054978558648379982710218188511633363515526976373885841042754367847826612031004812274165309040855550092691732536944925636859916075710045145126112310047715294243511031921714260942005669960863360867094759639055480092729462178151026147549549565349769664758966334011879760209070456377179196974500925890585075751855064861398914265771821555122750796729977944498119178471448582298440646618079691301487229439547840178521824717255197067333648424373754499381607853169981829 j.val
  caps := ![cap_adv350B1Span8_32_0,cap_adv350B1Span8_36_1,cap_adv350B1Span8_36_2,cap_adv350B1Span8_36_3,cap_adv350B1Span8_36_4,cap_adv350B1Span8_32_5,cap_adv350B1Span8_32_6,cap_adv350B1Span8_32_3,cap_adv350B1Span8_32_7,cap_adv350B1Span8_32_4,cap_adv350B1Span8_35_4,cap_adv350B1Span8_36_11]
  extra := asRow 0 0

private def leaf_adv350B1Span8_36_0 : ReplayLeaf 103 12 := (decodeReplayLeaf 16 4122968430001253980453592507929099865486504470781069613489851793899844862643003333448528381636128578238877487407404557955710075202600486932106161222807049446651707228714730809294615143795678546984854073496638476032433632246570390580047224279699584 (-94973995205256633/20000000000000000:ℚ) true)
private def leaf_adv350B1Span8_36_1 : ReplayLeaf 103 12 := (decodeReplayLeaf 16 4061395463789413931056987538856056487498472707070664247124822518935010228417708819298550311200364322409647980187330043354619346335049841330590215144916765060602815104787634150621054739141981181447177309754054103464522785524661753089843674276888704 (-467778193017352443/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_36_2 : ReplayLeaf 103 12 := (decodeReplayLeaf 16 4083983623150108172547496696747178559111114173321872374822679090653949275331460591530502647253211516015519864259172296411622466430896504280239491061477550103715247478528433142451463491388027094086498568249072216319589340458185406004668870096666754 (-470379827584245843/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_36_3 : ReplayLeaf 103 12 := (decodeReplayLeaf 16 4097588404253830450953301597857575328234035717497483512192450020973854166529132907148261862659554993356231008911240754591503028090412699722314944738646730717256508471644877968559243480526204135052818237602928899510648522584557483663776546251739266 (-47194678334159070663/10000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_36_4 : ReplayLeaf 103 12 := (decodeReplayLeaf 16 4109808790954788924142239854942657761811614204899186814421600532863267058372034691958779841796436169794338529937890860180806160400002810168020918481568918589320247439816591839510317525752757905432126398902233506928097505496589736494134467063980160 (-29584643200527171/6250000000000000:ℚ) true)
private def leaf_adv350B1Span8_36_5 : ReplayLeaf 103 12 := (decodeReplayLeaf 16 3803774746608315843707601094978674058777029854512919306149179764554244602072848725067386202207505253219214257856731776527602288068999793956977433027969164822672564628430661198626784985453188795231119503439719371168443795126438884965015588092645504 (-4381062905463057/1000000000000000:ℚ) true)
private def leaf_adv350B1Span8_36_6 : ReplayLeaf 103 12 := (decodeReplayLeaf 16 3422001877997458121316239175855509604091172279930775340133095405903483455708795364272223719650890431260768664924134190162466018843522709368515378367084470621012368129375098767026282523617059924394847966613238551275315791396429143048269129058160770 (-39413495323612611/10000000000000000:ℚ) true)
private def leaf_adv350B1Span8_36_7 : ReplayLeaf 103 12 := (decodeReplayLeaf 16 3949192342129511241215201639016115950623463357746598416796045441455036024048928191274078264021221313935546833715119902041813425045052973151770442009968811066800307064335581974401636632694118905065039271979748245553474293531239610508384497136410754 (-454855016750500107/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_36_8 : ReplayLeaf 103 12 := (decodeReplayLeaf 16 4074778819929487967455328566701507290702997321292102063591768557379669800308516354038713355636231990364536381908208645777301589347133998892556132834455026926976768543452989240985612734359034025515830390813787937392494730074126035628007281649692800 (-234659826467939433/50000000000000000:ℚ) true)
private def leaf_adv350B1Span8_36_9 : ReplayLeaf 103 12 := (decodeReplayLeaf 16 4116952578636227686808041843002094820365873221269912170182656922039865980966376722182185619800051978201540082372950344451682671406853773343766991667728623268257269428008837143848999971368567632706277895884931638121188363206288829072535868156203138 (-474177084948113481/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_36_10 : ReplayLeaf 103 12 := (decodeReplayLeaf 16 3919552575177527207658719735787331276430398647954980799360828035277896171485734860738613243894089448712283820623883040665606939837904145192558109214100261625813213252755644036226550918373100782434818841522513274173797705297536071831548350912454786 (-114816089590118439/25000000000000000:ℚ) true)
private def leaf_adv350B1Span8_36_11 : ReplayLeaf 103 12 := (decodeReplayLeaf 16 3263746661642428997043042040658980259903925240246976145482199160739759408284790319165647958879547730443769989059862130826488107878624404918181617919342256126088493415964014869432415956558622276284622013007822595137404683618585448064274769398301189 (-23137116718300629/5000000000000000:ℚ) true)
private def leaf_adv350B1Span8_36_12 : ReplayLeaf 103 12 := (decodeReplayLeaf 16 4067875731940918531674215429915251343387352957863122417779124542044984124379054043574184487210320116918005651907029624974547867453066304116998819670212056263410440088240451465424830951177751844098046134277938959621277821366047527118278992953696384 (-11713114429201281/2500000000000000:ℚ) true)
private def leaf_adv350B1Span8_36_13 : ReplayLeaf 103 12 := (decodeReplayLeaf 16 3902027444385104181063864926579745192110685083580536553570649341356149690753357236878378028138482573184213204547725814222852940957932011132097367903255053154688868278856085849632650783831726008995695300940805397509541918126042565446530277144887819 (-457847300033714619/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_36_14 : ReplayLeaf 103 12 := (decodeReplayLeaf 16 3682439310337819813518714019299990240572489948544058648942640709442794852429607200455022064828360754624727204910517547725966474184169325066497251390651140939337508925132911845927157625987928714535296231932609586504068964739737672868891140575822347 (-45715229206224441/10000000000000000:ℚ) true)
private def leaf_adv350B1Span8_36_15 : ReplayLeaf 103 12 := (decodeReplayLeaf 16 3621090894721392768504972152486191909270551761381271007423973691607177268764175857688144044145190741451789945874805189468717807091134447737495095126829962739964811690311579578593203250809459933695120759124646889634212113932287995454428806124634242 (-475289909282149143/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_36_16 : ReplayLeaf 103 12 := (decodeReplayLeaf 16 3502832121985317752356313921754242800156494856414550068873788625890820645545547095645088056204133328513713663379005928569227943801849591104548343683800586044718994324565247299621760895093873698121336650054650804446930318472652913097464997537390722 (-57574039642257159/12500000000000000:ℚ) true)
private def leaf_adv350B1Span8_36_17 : ReplayLeaf 103 12 := (decodeReplayLeaf 16 2257650727312794983956432669720038989325774996458204872286101545638037811494467725548422414841229440627552056939210077111003699742858777259849186923564306680548032296107417351271344312180583863725118717723360270481535387802647608302960521295004171 (-117585278333105103/25000000000000000:ℚ) true)

private def tree_adv350B1Span8_36 : ChartTree 103 12 :=
  .split 1 true
    (.split 2 false
      (.split 1 false
        (.split 2 true
          (.split 0 true
            (.split 0 false
              (.split 1 false
                (.split 2 false
                  (.split 1 true
                    (.split 2 true
                      (.leaf leaf_adv350B1Span8_36_0)
                      (.leaf leaf_adv350B1Span8_36_1))
                    (.leaf leaf_adv350B1Span8_36_2))
                  (.leaf leaf_adv350B1Span8_36_3))
                (.leaf leaf_adv350B1Span8_36_4))
              (.leaf leaf_adv350B1Span8_36_5))
            (.leaf leaf_adv350B1Span8_36_6))
          (.leaf leaf_adv350B1Span8_36_7))
        (.leaf leaf_adv350B1Span8_36_8))
      (.split 2 true
        (.leaf leaf_adv350B1Span8_36_9)
        (.split 1 false
          (.leaf leaf_adv350B1Span8_36_10)
          (.leaf leaf_adv350B1Span8_36_11))))
    (.split 2 false
      (.split 1 false
        (.leaf leaf_adv350B1Span8_36_12)
        (.split 2 true
          (.leaf leaf_adv350B1Span8_36_13)
          (.leaf leaf_adv350B1Span8_36_14)))
      (.split 2 true
        (.leaf leaf_adv350B1Span8_36_15)
        (.split 1 false
          (.leaf leaf_adv350B1Span8_36_16)
          (.leaf leaf_adv350B1Span8_36_17))))

private theorem support_adv350B1Span8_36 : ∀ j, ((model_adv350B1Span8_36.support j).witness).Valid supportGridAdverse375BLowerB1Span8N64 (18/13:ℚ) := by
  decide +kernel

private theorem leaf_adv350B1Span8_36_0_valid : leaf_adv350B1Span8_36_0.Valid model_adv350B1Span8_36 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_36) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false) leaf_adv350B1Span8_36_0 (by decide +kernel)
private theorem leaf_adv350B1Span8_36_1_valid : leaf_adv350B1Span8_36_1.Valid model_adv350B1Span8_36 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_36) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_adv350B1Span8_36_1 (by decide +kernel)
private theorem leaf_adv350B1Span8_36_2_valid : leaf_adv350B1Span8_36_2.Valid model_adv350B1Span8_36 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_36) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_adv350B1Span8_36_2 (by decide +kernel)
private theorem leaf_adv350B1Span8_36_3_valid : leaf_adv350B1Span8_36_3.Valid model_adv350B1Span8_36 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_36) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) leaf_adv350B1Span8_36_3 (by decide +kernel)
private theorem leaf_adv350B1Span8_36_4_valid : leaf_adv350B1Span8_36_4.Valid model_adv350B1Span8_36 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_36) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true) leaf_adv350B1Span8_36_4 (by decide +kernel)
private theorem leaf_adv350B1Span8_36_5_valid : leaf_adv350B1Span8_36_5.Valid model_adv350B1Span8_36 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_36) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false true) leaf_adv350B1Span8_36_5 (by decide +kernel)
private theorem leaf_adv350B1Span8_36_6_valid : leaf_adv350B1Span8_36_6.Valid model_adv350B1Span8_36 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_36) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true true) leaf_adv350B1Span8_36_6 (by decide +kernel)
private theorem leaf_adv350B1Span8_36_7_valid : leaf_adv350B1Span8_36_7.Valid model_adv350B1Span8_36 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_36) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_adv350B1Span8_36_7 (by decide +kernel)
private theorem leaf_adv350B1Span8_36_8_valid : leaf_adv350B1Span8_36_8.Valid model_adv350B1Span8_36 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_36) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv350B1Span8_36_8 (by decide +kernel)
private theorem leaf_adv350B1Span8_36_9_valid : leaf_adv350B1Span8_36_9.Valid model_adv350B1Span8_36 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_36) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 2 true false) leaf_adv350B1Span8_36_9 (by decide +kernel)
private theorem leaf_adv350B1Span8_36_10_valid : leaf_adv350B1Span8_36_10.Valid model_adv350B1Span8_36 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_36) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false) leaf_adv350B1Span8_36_10 (by decide +kernel)
private theorem leaf_adv350B1Span8_36_11_valid : leaf_adv350B1Span8_36_11.Valid model_adv350B1Span8_36 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_36) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true) leaf_adv350B1Span8_36_11 (by decide +kernel)
private theorem leaf_adv350B1Span8_36_12_valid : leaf_adv350B1Span8_36_12.Valid model_adv350B1Span8_36 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_36) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false false).bisect 1 false false) leaf_adv350B1Span8_36_12 (by decide +kernel)
private theorem leaf_adv350B1Span8_36_13_valid : leaf_adv350B1Span8_36_13.Valid model_adv350B1Span8_36 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false false).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_36) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false false).bisect 1 false true).bisect 2 true false) leaf_adv350B1Span8_36_13 (by decide +kernel)
private theorem leaf_adv350B1Span8_36_14_valid : leaf_adv350B1Span8_36_14.Valid model_adv350B1Span8_36 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false false).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_36) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false false).bisect 1 false true).bisect 2 true true) leaf_adv350B1Span8_36_14 (by decide +kernel)
private theorem leaf_adv350B1Span8_36_15_valid : leaf_adv350B1Span8_36_15.Valid model_adv350B1Span8_36 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_36) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 2 true false) leaf_adv350B1Span8_36_15 (by decide +kernel)
private theorem leaf_adv350B1Span8_36_16_valid : leaf_adv350B1Span8_36_16.Valid model_adv350B1Span8_36 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_36) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 1 false false) leaf_adv350B1Span8_36_16 (by decide +kernel)
private theorem leaf_adv350B1Span8_36_17_valid : leaf_adv350B1Span8_36_17.Valid model_adv350B1Span8_36 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_36) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 1 false true) leaf_adv350B1Span8_36_17 (by decide +kernel)

private theorem valid_adv350B1Span8_36 : tree_adv350B1Span8_36.Valid model_adv350B1Span8_36 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv350B1Span8_36_0_valid,leaf_adv350B1Span8_36_1_valid⟩,leaf_adv350B1Span8_36_2_valid⟩,leaf_adv350B1Span8_36_3_valid⟩,leaf_adv350B1Span8_36_4_valid⟩,leaf_adv350B1Span8_36_5_valid⟩,leaf_adv350B1Span8_36_6_valid⟩,leaf_adv350B1Span8_36_7_valid⟩,leaf_adv350B1Span8_36_8_valid⟩,⟨leaf_adv350B1Span8_36_9_valid,⟨leaf_adv350B1Span8_36_10_valid,leaf_adv350B1Span8_36_11_valid⟩⟩⟩,⟨⟨leaf_adv350B1Span8_36_12_valid,⟨leaf_adv350B1Span8_36_13_valid,leaf_adv350B1Span8_36_14_valid⟩⟩,⟨leaf_adv350B1Span8_36_15_valid,⟨leaf_adv350B1Span8_36_16_valid,leaf_adv350B1Span8_36_17_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350B1Span8_36 (p : ℝ) (hpa : (71/20 : ℝ)≤p) (hpb : p≤(18/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B1Span8_36.orders model_adv350B1Span8_36.signs := by
    simpa only [model_adv350B1Span8_36,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B1Span8_36.orders model_adv350B1Span8_36.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B1Span8_36.orders model_adv350B1Span8_36.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B1Span8_36.caps j).Valid (71/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B1Span8_32_0_valid
    · exact cap_adv350B1Span8_36_1_valid
    · exact cap_adv350B1Span8_36_2_valid
    · exact cap_adv350B1Span8_36_3_valid
    · exact cap_adv350B1Span8_36_4_valid
    · exact cap_adv350B1Span8_32_5_valid
    · exact cap_adv350B1Span8_32_6_valid
    · exact cap_adv350B1Span8_32_3_valid
    · exact cap_adv350B1Span8_32_7_valid
    · exact cap_adv350B1Span8_32_4_valid
    · exact cap_adv350B1Span8_35_4_valid
    · exact cap_adv350B1Span8_36_11_valid
  have hExtra : model_adv350B1Span8_36.extra.eval (chartPoint p X)≤model_adv350B1Span8_36.extra.bound := by
    simp only [model_adv350B1Span8_36,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B1Span8_36.signs i (model_adv350B1Span8_36.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B1Span8_36 p (71/20 : ℝ) (18/5:ℚ) (18/13:ℚ) supportGridAdverse375BLowerB1Span8N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB1Span8N64,support_adv350B1Span8_36,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B1Span8_36 valid_adv350B1Span8_36
private def model_adv350B1Span8_37 : ChartReplay 64 17 4 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB1Span8N64 (by decide) (18/13:ℚ) 27884478752284081077039860859871188878927305900845046324200310526329832383323858494979056834376215241315215697125696329252030469244061208601636854199460621990181094336698149332077316102357197378731657939813902649802183841401767488528810197867376796338083927064800958485016487638756055133035853636239461648041913918984969114834487910404733107706855909026886216428423089600464134452091124413683217361019544829671528176582206405605214320156497 j.val
  caps := ![cap_adv350B1Span8_32_0,cap_adv350B1Span8_32_7,cap_adv350B1Span8_32_5,cap_adv350B1Span8_32_6]
  extra := asRow 0 0

private def leaf_adv350B1Span8_37_0 : ReplayLeaf 17 4 := (decodeReplayLeaf 16 4123048784784556507391972138395490220436677669516931797566777668394440249112259877876805426069093249858605506589716376722214928339066343682459117357668566437372517378274595592189341931175259637959350384715761988719999231553724556157181742115029504 (-237439613602486167/50000000000000000:ℚ) true)
private def leaf_adv350B1Span8_37_1 : ReplayLeaf 17 4 := (decodeReplayLeaf 16 3964805810487276280652512686858480913617013830753937877819583009014346571000225304302361489730352934226909627318593847298236519778267332419916087078647478714081504628867968617300721775136265718273536499098890501959771216697267572789999760597270658 (-456653323303734273/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_37_2 : ReplayLeaf 17 4 := (decodeReplayLeaf 16 3977480794281582036422016232236859174409017337539321988623485766871367072234027420601167123215633724479261478096242600324217836004690638958637564266653774805147605099843964994688775841706785299693737140635888960439860396079136901857122048046813312 (-458113186695765249/100000000000000000:ℚ) true)

private def tree_adv350B1Span8_37 : ChartTree 17 4 :=
  .split 1 true
    (.split 1 false
      (.leaf leaf_adv350B1Span8_37_0)
      (.leaf leaf_adv350B1Span8_37_1))
    (.leaf leaf_adv350B1Span8_37_2)

private theorem support_adv350B1Span8_37 : ∀ j, ((model_adv350B1Span8_37.support j).witness).Valid supportGridAdverse375BLowerB1Span8N64 (18/13:ℚ) := by
  decide +kernel

private theorem leaf_adv350B1Span8_37_0_valid : leaf_adv350B1Span8_37_0.Valid model_adv350B1Span8_37 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_37) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) leaf_adv350B1Span8_37_0 (by decide +kernel)
private theorem leaf_adv350B1Span8_37_1_valid : leaf_adv350B1Span8_37_1.Valid model_adv350B1Span8_37 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_37) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_adv350B1Span8_37_1 (by decide +kernel)
private theorem leaf_adv350B1Span8_37_2_valid : leaf_adv350B1Span8_37_2.Valid model_adv350B1Span8_37 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_37) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B1Span8_37_2 (by decide +kernel)

private theorem valid_adv350B1Span8_37 : tree_adv350B1Span8_37.Valid model_adv350B1Span8_37 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv350B1Span8_37_0_valid,leaf_adv350B1Span8_37_1_valid⟩,leaf_adv350B1Span8_37_2_valid⟩

theorem middlePrimal_replay_adv350B1Span8_37 (p : ℝ) (hpa : (71/20 : ℝ)≤p) (hpb : p≤(18/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B1Span8_37.orders model_adv350B1Span8_37.signs := by
    simpa only [model_adv350B1Span8_37,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B1Span8_37.orders model_adv350B1Span8_37.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B1Span8_37.orders model_adv350B1Span8_37.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B1Span8_37.caps j).Valid (71/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B1Span8_32_0_valid
    · exact cap_adv350B1Span8_32_7_valid
    · exact cap_adv350B1Span8_32_5_valid
    · exact cap_adv350B1Span8_32_6_valid
  have hExtra : model_adv350B1Span8_37.extra.eval (chartPoint p X)≤model_adv350B1Span8_37.extra.bound := by
    simp only [model_adv350B1Span8_37,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B1Span8_37.signs i (model_adv350B1Span8_37.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B1Span8_37 p (71/20 : ℝ) (18/5:ℚ) (18/13:ℚ) supportGridAdverse375BLowerB1Span8N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB1Span8N64,support_adv350B1Span8_37,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B1Span8_37 valid_adv350B1Span8_37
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
    let O : Fin 6 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 6 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![true,false,true]],![![true,true,true],![true,false,false],![false,true,true]],![![true,true,true],![true,false,false],![false,false,true]],![![true,true,true],![true,false,false],![true,true,false]],![![true,true,true],![true,false,false],![true,false,false]],![![true,true,true],![true,false,false],![false,true,false]]]
    OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B1Span8_32 p ha hb X h
  · exact middlePrimal_replay_adv350B1Span8_33 p ha hb X h
  · exact middlePrimal_replay_adv350B1Span8_34 p ha hb X h
  · exact middlePrimal_replay_adv350B1Span8_35 p ha hb X h
  · exact middlePrimal_replay_adv350B1Span8_36 p ha hb X h
  · exact middlePrimal_replay_adv350B1Span8_37 p ha hb X h

#print axioms solution
