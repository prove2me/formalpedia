-- Prove2me | solution 1 for Hlawka330.advB2Span2Cap64p28
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:31:00.100136+00:00
-- url     : https://prove2.me/submissions/d9bb0ab3-e37a-4462-8b1d-b2319039d242

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower330B2Span2N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10110187888589, 10110187888592), (10220724972794, 10220724972797), (10331609660340, 10331609660343),
  (10442840378331, 10442840378334), (10554415572870, 10554415572873), (10666333708688, 10666333708691), (10778593268780, 10778593268783),
  (10891192754058, 10891192754061), (11004130683008, 11004130683011), (11117405591354, 11117405591357), (11231016031737, 11231016031740),
  (11344960573399, 11344960573402), (11459237801874, 11459237801877), (11573846318686, 11573846318689), (11688784741062, 11688784741065),
  (11804051701643, 11804051701646), (11919645848206, 11919645848209), (12035565843397, 12035565843400), (12151810364461, 12151810364464),
  (12268378102989, 12268378102992), (12385267764664, 12385267764667), (12502478069015, 12502478069018), (12620007749182, 12620007749185),
  (12737855551673, 12737855551676), (12856020236147, 12856020236150), (12974500575182, 12974500575185), (13093295354061, 13093295354064),
  (13212403370558, 13212403370561), (13331823434733, 13331823434736), (13451554368726, 13451554368729), (13571595006558, 13571595006561),
  (13691944193940, 13691944193943), (13812600788082, 13812600788085), (13933563657507, 13933563657510), (14054831681870, 14054831681873),
  (14176403751782, 14176403751785), (14298278768635, 14298278768638), (14420455644434, 14420455644437), (14542933301628, 14542933301631),
  (14665710672953, 14665710672956), (14788786701269, 14788786701272), (14912160339403, 14912160339406), (15035830550003, 15035830550006),
  (15159796305384, 15159796305387), (15284056587383, 15284056587386), (15408610387218, 15408610387221), (15533456705346, 15533456705349),
  (15658594551326, 15658594551329), (15784022943687, 15784022943690), (15909740909795, 15909740909798), (16035747485724, 16035747485727),
  (16162041716129, 16162041716132), (16288622654126, 16288622654129), (16415489361166, 16415489361169), (16542640906917, 16542640906920),
  (16670076369152, 16670076369155), (16797794833630, 16797794833633), (16925795393985, 16925795393988), (17054077151616, 17054077151619),
  (17182639215581, 17182639215584), (17311480702490, 17311480702493), (17440600736401, 17440600736404), (17569998448718, 17569998448721),
  (17699672978095, 17699672978098), (17829623470331, 17829623470334), (17959849078279, 17959849078282), (18090348961753, 18090348961756),
  (18221122287430, 18221122287433), (18352168228764, 18352168228767), (18483485965893, 18483485965896), (18615074685555, 18615074685558),
  (18746933580999, 18746933581002), (18879061851903, 18879061851906), (19011458704288, 19011458704291), (19144123350439, 19144123350442),
  (19277055008825, 19277055008828), (19410252904019, 19410252904022), (19543716266621, 19543716266624), (19677444333183, 19677444333186),
  (19811436346133, 19811436346136), (19945691553704, 19945691553707), (20080209209858, 20080209209861), (20214988574219, 20214988574222),
  (20350028912004, 20350028912007), (20485329493949, 20485329493952), (20620889596249, 20620889596252), (20756708500484, 20756708500487),
  (20892785493563, 20892785493566), (21029119867651, 21029119867654), (21165710920112, 21165710920115), (21302557953448, 21302557953451),
  (21439660275231, 21439660275234), (21577017198052, 21577017198055), (21714628039455, 21714628039458), (21852492121884, 21852492121887),
  (21990608772623, 21990608772626), (22128977323740, 22128977323743), (22267597112037, 22267597112040), (22406467478987, 22406467478990),
  (22545587770686, 22545587770689), (22684957337802, 22684957337805), (22824575535518, 22824575535521), (22964441723486, 22964441723489),
  (23104555265772, 23104555265775), (23244915530812, 23244915530815), (23385521891359, 23385521891362), (23526373724437, 23526373724440),
  (23667470411294, 23667470411297), (23808811337354, 23808811337357), (23950395892175, 23950395892178), (24092223469398, 24092223469401),
  (24234293466709, 24234293466712), (24376605285792, 24376605285795), (24519158332284, 24519158332287), (24661952015737, 24661952015740),
  (24804985749575, 24804985749578), (24948258951049, 24948258951052), (25091771041202, 25091771041205), (25235521444825, 25235521444828),
  (25379509590422, 25379509590425), (25523734910164, 25523734910167), (25668196839858, 25668196839861), (25812894818905, 25812894818908),
  (25957828290266, 25957828290269), (26102996700423, 26102996700426), (26248399499341, 26248399499344), (26394036140438, 26394036140441),
  (26539906080546, 26539906080549)
]

def supportGridAdverse375BLower330B2Span2N128 : PowerGrid 128 := ⟨fun i => gridExponentsAdverse375BLower330B2Span2N128[i.val]!⟩

theorem supportGridValidAdverse375BLower330B2Span2N128 : supportGridAdverse375BLower330B2Span2N128.Valid (69/49:ℚ) (69/49:ℚ) := by
  refine ⟨?_, by decide +kernel⟩
  intro i
  fin_cases i <;> decide +kernel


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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (17/5 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (11306742163/50000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1552980119343/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (61306742163/50000000000 : ℝ) ^ (17/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(61306742163/50000000000:ℚ)) (y:=(2:ℚ)) (p:=(17/5:ℚ)) ⟨61306742163, 50000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13814328551943/10000000000000 : ℝ) ^ (17/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13814328551943/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(17/5:ℚ)) ⟨13814328551943, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (17/5 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(12359/10000:ℚ),(2150439/1000000:ℚ),(361943/500000:ℚ),(11306742163/50000000000:ℚ),(1552980119343/10000000000000:ℚ)⟩
private def cap_Hlawka330_advB2Span2Cap64p28_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5395607/100000000:ℚ),(5653371/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p28_0_0_valid : cap_Hlawka330_advB2Span2Cap64p28_0_0.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p28_0_0) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p28_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5653371/25000000:ℚ),(5395607/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p28_0_1_valid : cap_Hlawka330_advB2Span2Cap64p28_0_1.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p28_0_1) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p28_0_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4139106125491/5000000000000:ℚ),(19915681/50000000:ℚ),(1268841/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p28_0_2_valid : cap_Hlawka330_advB2Span2Cap64p28_0_2.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p28_0_2) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p28_0_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3355939925491/5000000000000:ℚ),(38116687/100000000:ℚ),(38116687/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p28_0_3_valid : cap_Hlawka330_advB2Span2Cap64p28_0_3.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p28_0_3) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p28_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5395607/100000000:ℚ),(5395607/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p28_0_4_valid : cap_Hlawka330_advB2Span2Cap64p28_0_4.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p28_0_4) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p28_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(827821228489/1000000000000:ℚ),(863841/4000000:ℚ),(19915681/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p28_0_5_valid : cap_Hlawka330_advB2Span2Cap64p28_0_5.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p28_0_5) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p28_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4139106125491/5000000000000:ℚ),(1268841/25000000:ℚ),(19915681/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p28_0_6_valid : cap_Hlawka330_advB2Span2Cap64p28_0_6.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p28_0_6) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB2Span2Cap64p28_0 : ChartReplay 128 18 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 5152800209421217824907923541787868966212066218972589982684477201363166894466236060924294644935885547172053946539466923538362555646982040689201755156493295629537544174693303726477991828117093477352041565157923327977072083447821147253548421101101428759523328896899594118858667580269605394190909859131960955850980609022527630568670401492878815050953427977426557296623038938005113337188416617059765215087341755233985775322106611971883749630995946935505170128093620993724 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p28_0_0,cap_Hlawka330_advB2Span2Cap64p28_0_1,cap_Hlawka330_advB2Span2Cap64p28_0_2,cap_Hlawka330_advB2Span2Cap64p28_0_3,cap_Hlawka330_advB2Span2Cap64p28_0_4,cap_Hlawka330_advB2Span2Cap64p28_0_5,cap_Hlawka330_advB2Span2Cap64p28_0_6]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p28_0_0 : ReplayLeaf 18 7 := (decodeReplayLeaf 16 2780080281233635049897817781932611882381255513742037974961503355142476222438880482521600953724575324603781911575115275286864605199418930967968502830490211039177454656751440970325594453741583904711610651246758059838447727813071384496124538880721029 (-2203816237804045176933/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p28_0_1 : ReplayLeaf 18 7 := (decodeReplayLeaf 16 2563849961298069800332194013396684735234792457803063026111092333665866305101389914378179619062501807533135397351343351135110107973356020467220224456934297983907715116385623975061479252342815938710387141639690986246407124932019462490738237310066821 (-540001119149195354799/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p28_0_2 : ReplayLeaf 18 7 := (decodeReplayLeaf 16 1870036782246458746356128460652540996005321444106921751434650616778346566393731983369070959290847760510165822079822192955585186560241044203394701439726927478588553075050683350659177752172243325860317465041228315450626020165480608706910757568901635 (-1103502890627256534633/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p28_0_3 : ReplayLeaf 18 7 := (decodeReplayLeaf 16 2265282400065882808981752637316156160789631504769690299907078077274997134880045532395666253793675618386445805178159124203004432525745485466663093977023385078964109964829197832822901607974577247867581973145478080750055221356011835250966704605794440 (-2183500048211539242999/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p28_0_4 : ReplayLeaf 18 7 := (decodeReplayLeaf 16 3160103603510736126513986015123035402658816097015025738009735927855279968519866675732968382938681601324810334540979880858326640003840677871056021613153788461974022873370196296773312079063996928537811001559145046256186339129433863328519509084696707 (-1308291678783025911/312500000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p28_0_5 : ReplayLeaf 18 7 := (decodeReplayLeaf 16 3180328368505876555657238100592082594367784587367791955762443304883918552940612528869693077247319855362254864779068712687796468543311110463503476404234184010547453497066001981659660377676245090696822479689975002862630137177345822711037479171313795 (-20719211891074168299/5000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p28_0_6 : ReplayLeaf 18 7 := (decodeReplayLeaf 16 2084598092960089066958941388735899156441157238467281847294973634027400707539244432855695253763605109929008969017150916908636357969407810659883185539474503739876495287660665366643728755331683139911427007817191100294054900360632474765970396639019146 (-433752263170704502623/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p28_0_7 : ReplayLeaf 18 7 := (decodeReplayLeaf 16 1769242633281214787200115584630842828023797154371971368680909124349420299913629343122175770099440716749326031752728790529808932017711947456283932579224118333909783367774914934773870687921588615903726417542007603586467655415843592847008372077036035 (-1084572764984680956939/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p28_0 : ChartTree 18 7 :=
  .split 2 true
    (.split 1 false
      (.leaf leaf_Hlawka330_advB2Span2Cap64p28_0_0)
      (.split 1 true
        (.leaf leaf_Hlawka330_advB2Span2Cap64p28_0_1)
        (.split 2 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p28_0_2)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p28_0_3))))
    (.split 1 false
      (.leaf leaf_Hlawka330_advB2Span2Cap64p28_0_4)
      (.split 1 true
        (.leaf leaf_Hlawka330_advB2Span2Cap64p28_0_5)
        (.split 2 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p28_0_6)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p28_0_7))))

private theorem support_Hlawka330_advB2Span2Cap64p28_0 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p28_0.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p28_0_0_valid : leaf_Hlawka330_advB2Span2Cap64p28_0_0.Valid model_Hlawka330_advB2Span2Cap64p28_0 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p28_0) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p28_0_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p28_0_1_valid : leaf_Hlawka330_advB2Span2Cap64p28_0_1.Valid model_Hlawka330_advB2Span2Cap64p28_0 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p28_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p28_0_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p28_0_2_valid : leaf_Hlawka330_advB2Span2Cap64p28_0_2.Valid model_Hlawka330_advB2Span2Cap64p28_0 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p28_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 2 false false) leaf_Hlawka330_advB2Span2Cap64p28_0_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p28_0_3_valid : leaf_Hlawka330_advB2Span2Cap64p28_0_3.Valid model_Hlawka330_advB2Span2Cap64p28_0 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p28_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p28_0_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p28_0_4_valid : leaf_Hlawka330_advB2Span2Cap64p28_0_4.Valid model_Hlawka330_advB2Span2Cap64p28_0 (((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p28_0) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p28_0_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p28_0_5_valid : leaf_Hlawka330_advB2Span2Cap64p28_0_5.Valid model_Hlawka330_advB2Span2Cap64p28_0 ((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p28_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false true).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p28_0_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p28_0_6_valid : leaf_Hlawka330_advB2Span2Cap64p28_0_6.Valid model_Hlawka330_advB2Span2Cap64p28_0 (((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p28_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 2 false false) leaf_Hlawka330_advB2Span2Cap64p28_0_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p28_0_7_valid : leaf_Hlawka330_advB2Span2Cap64p28_0_7.Valid model_Hlawka330_advB2Span2Cap64p28_0 (((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p28_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p28_0_7 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p28_0 : tree_Hlawka330_advB2Span2Cap64p28_0.Valid model_Hlawka330_advB2Span2Cap64p28_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_Hlawka330_advB2Span2Cap64p28_0_0_valid,⟨leaf_Hlawka330_advB2Span2Cap64p28_0_1_valid,⟨leaf_Hlawka330_advB2Span2Cap64p28_0_2_valid,leaf_Hlawka330_advB2Span2Cap64p28_0_3_valid⟩⟩⟩,⟨leaf_Hlawka330_advB2Span2Cap64p28_0_4_valid,⟨leaf_Hlawka330_advB2Span2Cap64p28_0_5_valid,⟨leaf_Hlawka330_advB2Span2Cap64p28_0_6_valid,leaf_Hlawka330_advB2Span2Cap64p28_0_7_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p28_0 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p28_0.orders model_Hlawka330_advB2Span2Cap64p28_0.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p28_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p28_0.orders model_Hlawka330_advB2Span2Cap64p28_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p28_0.orders model_Hlawka330_advB2Span2Cap64p28_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p28_0.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p28_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p28_0_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p28_0_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p28_0_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p28_0_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p28_0_5_valid
    · exact cap_Hlawka330_advB2Span2Cap64p28_0_6_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p28_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p28_0.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p28_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p28_0.signs i (model_Hlawka330_advB2Span2Cap64p28_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p28_0 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p28_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p28_0 valid_Hlawka330_advB2Span2Cap64p28_0

private def model_Hlawka330_advB2Span2Cap64p28_1 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,false,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 1233682120265438553249356942913147754660128277690988 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p28_1_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 14 174512358119531511808695361295144176118280193134063439112323518792030586112228759497275540776808235993866878687112008000800761698266253577437906163902820428761498197331562954983178439119324191579860127691808835420194 (-1019178951383625103143/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p28_1 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p28_1_0

private theorem support_Hlawka330_advB2Span2Cap64p28_1 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p28_1.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p28_1_0_valid : leaf_Hlawka330_advB2Span2Cap64p28_1_0.Valid model_Hlawka330_advB2Span2Cap64p28_1 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p28_1) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p28_1_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p28_1 : tree_Hlawka330_advB2Span2Cap64p28_1.Valid model_Hlawka330_advB2Span2Cap64p28_1 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p28_1_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p28_1 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,false,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p28_1.orders model_Hlawka330_advB2Span2Cap64p28_1.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p28_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p28_1.orders model_Hlawka330_advB2Span2Cap64p28_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p28_1.orders model_Hlawka330_advB2Span2Cap64p28_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p28_1.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p28_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p28_1.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p28_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p28_1.signs i (model_Hlawka330_advB2Span2Cap64p28_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p28_1 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p28_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p28_1 valid_Hlawka330_advB2Span2Cap64p28_1

private def model_Hlawka330_advB2Span2Cap64p28_2 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 1233682120265438553249356942913147754660128277690988 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p28_2_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 14 174512358119531509922154966314765612213590085103706065241656081782753901303273991485945807130200033294213780603362252321503431198659569426602036107347253621424730612956069771714645575220167734079029913583839499411490 (-636986841825627309/156250000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p28_2 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p28_2_0

private theorem support_Hlawka330_advB2Span2Cap64p28_2 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p28_2.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p28_2_0_valid : leaf_Hlawka330_advB2Span2Cap64p28_2_0.Valid model_Hlawka330_advB2Span2Cap64p28_2 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p28_2) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p28_2_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p28_2 : tree_Hlawka330_advB2Span2Cap64p28_2.Valid model_Hlawka330_advB2Span2Cap64p28_2 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p28_2_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p28_2 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p28_2.orders model_Hlawka330_advB2Span2Cap64p28_2.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p28_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p28_2.orders model_Hlawka330_advB2Span2Cap64p28_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p28_2.orders model_Hlawka330_advB2Span2Cap64p28_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p28_2.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p28_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p28_2.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p28_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p28_2.signs i (model_Hlawka330_advB2Span2Cap64p28_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p28_2 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p28_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p28_2 valid_Hlawka330_advB2Span2Cap64p28_2

private def model_Hlawka330_advB2Span2Cap64p28_3 : ChartReplay 128 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![false,false,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p28_3_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 15 460966109541417786448819179240247431515480894835334915600076222035415603706521507260325043165712578308439666728829690441374589601917240390296796720554120428990318580452846641083292141311984260341970314656386638983869906533083824128 (-1921069001576044147353/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p28_3 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p28_3_0

private theorem support_Hlawka330_advB2Span2Cap64p28_3 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p28_3.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p28_3_0_valid : leaf_Hlawka330_advB2Span2Cap64p28_3_0.Valid model_Hlawka330_advB2Span2Cap64p28_3 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p28_3) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p28_3_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p28_3 : tree_Hlawka330_advB2Span2Cap64p28_3.Valid model_Hlawka330_advB2Span2Cap64p28_3 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p28_3_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p28_3 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![false,false,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p28_3.orders model_Hlawka330_advB2Span2Cap64p28_3.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p28_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p28_3.orders model_Hlawka330_advB2Span2Cap64p28_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p28_3.orders model_Hlawka330_advB2Span2Cap64p28_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p28_3.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p28_3.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p28_3.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p28_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p28_3.signs i (model_Hlawka330_advB2Span2Cap64p28_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p28_3 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p28_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p28_3 valid_Hlawka330_advB2Span2Cap64p28_3

private def model_Hlawka330_advB2Span2Cap64p28_4 : ChartReplay 128 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![false,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p28_4_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 1940163690957635289829598179671498513901697989105766222491097160151155991468761898292497343083111942340333171648820769322907448546934811959342870074094818361756382915021136127698298526358867690308835417713415358585776832278940021629407942215356416 (-949457676231054497883/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p28_4 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p28_4_0

private theorem support_Hlawka330_advB2Span2Cap64p28_4 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p28_4.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p28_4_0_valid : leaf_Hlawka330_advB2Span2Cap64p28_4_0.Valid model_Hlawka330_advB2Span2Cap64p28_4 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p28_4) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p28_4_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p28_4 : tree_Hlawka330_advB2Span2Cap64p28_4.Valid model_Hlawka330_advB2Span2Cap64p28_4 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p28_4_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p28_4 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![false,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p28_4.orders model_Hlawka330_advB2Span2Cap64p28_4.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p28_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p28_4.orders model_Hlawka330_advB2Span2Cap64p28_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p28_4.orders model_Hlawka330_advB2Span2Cap64p28_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p28_4.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p28_4.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p28_4.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p28_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p28_4.signs i (model_Hlawka330_advB2Span2Cap64p28_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p28_4 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p28_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p28_4 valid_Hlawka330_advB2Span2Cap64p28_4

private def model_Hlawka330_advB2Span2Cap64p28_5 : ChartReplay 128 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![false,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 108722317378374531686608043686445613324816960520724596642173206255080556221768 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p28_5_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 595558007534921590942675245959646706931483239949125133768446568314892047113778809739644638636741691601660636777471011148140883499726244153842706780168257902658344642721216165452981191319800993895489371402376905829851801499337625842045658777378816 (-13165891107233879271/3125000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p28_5 : ChartTree 3 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p28_5_0

private theorem support_Hlawka330_advB2Span2Cap64p28_5 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p28_5.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p28_5_0_valid : leaf_Hlawka330_advB2Span2Cap64p28_5_0.Valid model_Hlawka330_advB2Span2Cap64p28_5 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p28_5) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p28_5_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p28_5 : tree_Hlawka330_advB2Span2Cap64p28_5.Valid model_Hlawka330_advB2Span2Cap64p28_5 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p28_5_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p28_5 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![false,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p28_5.orders model_Hlawka330_advB2Span2Cap64p28_5.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p28_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p28_5.orders model_Hlawka330_advB2Span2Cap64p28_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p28_5.orders model_Hlawka330_advB2Span2Cap64p28_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p28_5.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p28_5.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p28_5.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p28_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p28_5.signs i (model_Hlawka330_advB2Span2Cap64p28_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p28_5 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p28_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p28_5 valid_Hlawka330_advB2Span2Cap64p28_5

private def model_Hlawka330_advB2Span2Cap64p28_6 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![false,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 1701226358537347759344762623562413128941286098214204 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p28_6_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 8 24639829133710000258847387977642765494762088198605640545660506059314055895017300740516167430777175829365743375700540264448 (-204218353078315179/50000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p28_6 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p28_6_0

private theorem support_Hlawka330_advB2Span2Cap64p28_6 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p28_6.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p28_6_0_valid : leaf_Hlawka330_advB2Span2Cap64p28_6_0.Valid model_Hlawka330_advB2Span2Cap64p28_6 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p28_6) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p28_6_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p28_6 : tree_Hlawka330_advB2Span2Cap64p28_6.Valid model_Hlawka330_advB2Span2Cap64p28_6 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p28_6_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p28_6 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![false,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p28_6.orders model_Hlawka330_advB2Span2Cap64p28_6.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p28_6,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p28_6.orders model_Hlawka330_advB2Span2Cap64p28_6.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p28_6.orders model_Hlawka330_advB2Span2Cap64p28_6.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p28_6.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p28_6.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p28_6.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p28_6,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p28_6.signs i (model_Hlawka330_advB2Span2Cap64p28_6.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p28_6 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p28_6,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p28_6 valid_Hlawka330_advB2Span2Cap64p28_6

private def model_Hlawka330_advB2Span2Cap64p28_7 : ChartReplay 128 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,false,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p28_7_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 2208696379335758718337300166397162432292400638231812310125123927170420521205487782685180849335302475095496117458281667944775157806575987339602179399220380251866259946455987033829572927050220359999943683638343152007257438666933222087520515390840832 (-1942708400263391962647/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p28_7 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p28_7_0

private theorem support_Hlawka330_advB2Span2Cap64p28_7 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p28_7.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p28_7_0_valid : leaf_Hlawka330_advB2Span2Cap64p28_7_0.Valid model_Hlawka330_advB2Span2Cap64p28_7 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p28_7) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p28_7_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p28_7 : tree_Hlawka330_advB2Span2Cap64p28_7.Valid model_Hlawka330_advB2Span2Cap64p28_7 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p28_7_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p28_7 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,false,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p28_7.orders model_Hlawka330_advB2Span2Cap64p28_7.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p28_7,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p28_7.orders model_Hlawka330_advB2Span2Cap64p28_7.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p28_7.orders model_Hlawka330_advB2Span2Cap64p28_7.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p28_7.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p28_7.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p28_7.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p28_7,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p28_7.signs i (model_Hlawka330_advB2Span2Cap64p28_7.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p28_7 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p28_7,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p28_7 valid_Hlawka330_advB2Span2Cap64p28_7

private def model_Hlawka330_advB2Span2Cap64p28_8 : ChartReplay 128 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p28_8_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 2241228084984828063238907745796070051610890486664440475214979157314163174256060575899174289876230591379810644762349015201893321849972341469038687948921918430271145221168073527765221631670875837827927900378569473295781865959758494294953118368878592 (-2137034138915141896071/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p28_8 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p28_8_0

private theorem support_Hlawka330_advB2Span2Cap64p28_8 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p28_8.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p28_8_0_valid : leaf_Hlawka330_advB2Span2Cap64p28_8_0.Valid model_Hlawka330_advB2Span2Cap64p28_8 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p28_8) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p28_8_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p28_8 : tree_Hlawka330_advB2Span2Cap64p28_8.Valid model_Hlawka330_advB2Span2Cap64p28_8 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p28_8_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p28_8 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p28_8.orders model_Hlawka330_advB2Span2Cap64p28_8.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p28_8,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p28_8.orders model_Hlawka330_advB2Span2Cap64p28_8.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p28_8.orders model_Hlawka330_advB2Span2Cap64p28_8.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p28_8.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p28_8.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p28_8.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p28_8,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p28_8.signs i (model_Hlawka330_advB2Span2Cap64p28_8.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p28_8 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p28_8,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p28_8 valid_Hlawka330_advB2Span2Cap64p28_8

private def model_Hlawka330_advB2Span2Cap64p28_9 : ChartReplay 128 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p28_9_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 13 29381346818041862530117023666267374239777859927162244143753620613957360414256318998943245042496086473547135997639547233201254962201497828116731568394763631497181777126873216763662327723162604759609344 (-202019043597678711/50000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p28_9 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p28_9_0

private theorem support_Hlawka330_advB2Span2Cap64p28_9 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p28_9.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p28_9_0_valid : leaf_Hlawka330_advB2Span2Cap64p28_9_0.Valid model_Hlawka330_advB2Span2Cap64p28_9 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p28_9) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p28_9_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p28_9 : tree_Hlawka330_advB2Span2Cap64p28_9.Valid model_Hlawka330_advB2Span2Cap64p28_9 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p28_9_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p28_9 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p28_9.orders model_Hlawka330_advB2Span2Cap64p28_9.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p28_9,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p28_9.orders model_Hlawka330_advB2Span2Cap64p28_9.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p28_9.orders model_Hlawka330_advB2Span2Cap64p28_9.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p28_9.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p28_9.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p28_9.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p28_9,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p28_9.signs i (model_Hlawka330_advB2Span2Cap64p28_9.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p28_9 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p28_9,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p28_9 valid_Hlawka330_advB2Span2Cap64p28_9

private def model_Hlawka330_advB2Span2Cap64p28_10 : ChartReplay 128 1 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 18169846143731014246931900 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p28_10_0 : ReplayLeaf 1 0 := (decodeReplayLeaf 12 1909639915188951294430500357602360337326390261729058298023213565085493651092323953232090978890819320006173981371205889845145677851369939662830508973390215114032104171904931715898687488 (-216968977602920211/50000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p28_10 : ChartTree 1 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p28_10_0

private theorem support_Hlawka330_advB2Span2Cap64p28_10 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p28_10.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p28_10_0_valid : leaf_Hlawka330_advB2Span2Cap64p28_10_0.Valid model_Hlawka330_advB2Span2Cap64p28_10 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p28_10) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p28_10_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p28_10 : tree_Hlawka330_advB2Span2Cap64p28_10.Valid model_Hlawka330_advB2Span2Cap64p28_10 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p28_10_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p28_10 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p28_10.orders model_Hlawka330_advB2Span2Cap64p28_10.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p28_10,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p28_10.orders model_Hlawka330_advB2Span2Cap64p28_10.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p28_10.orders model_Hlawka330_advB2Span2Cap64p28_10.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p28_10.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p28_10.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p28_10.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p28_10,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p28_10.signs i (model_Hlawka330_advB2Span2Cap64p28_10.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p28_10 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p28_10,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p28_10 valid_Hlawka330_advB2Span2Cap64p28_10

private def model_Hlawka330_advB2Span2Cap64p28_11 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 2240295851676954478019221576524066970048707376977584 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p28_11_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 755585660634449419347740589132454115865810785664726720314288460292068859670314372491863816931632360650532446340820750979071174905516392332195963000130810222790939304535860772028714897449783402656319573472291444289930724473704914978 (-1959648525875102330253/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p28_11 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p28_11_0

private theorem support_Hlawka330_advB2Span2Cap64p28_11 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p28_11.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p28_11_0_valid : leaf_Hlawka330_advB2Span2Cap64p28_11_0.Valid model_Hlawka330_advB2Span2Cap64p28_11 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p28_11) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p28_11_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p28_11 : tree_Hlawka330_advB2Span2Cap64p28_11.Valid model_Hlawka330_advB2Span2Cap64p28_11 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p28_11_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p28_11 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p28_11.orders model_Hlawka330_advB2Span2Cap64p28_11.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p28_11,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p28_11.orders model_Hlawka330_advB2Span2Cap64p28_11.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p28_11.orders model_Hlawka330_advB2Span2Cap64p28_11.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p28_11.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p28_11.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p28_11.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p28_11,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p28_11.signs i (model_Hlawka330_advB2Span2Cap64p28_11.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p28_11 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p28_11,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p28_11 valid_Hlawka330_advB2Span2Cap64p28_11

private def model_Hlawka330_advB2Span2Cap64p28_12 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 2240295851676954478019221576524066970048707376977584 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p28_12_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 16 3511998089231252636008512344708280699107907186139921719958642315265204331036498008979472060204037036279383098558053372065400581721565360958924579164934615687792715701530194182457611631687818623292133799553419036290713294221381552337107611201167394 (-2022502110416233860663/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p28_12 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p28_12_0

private theorem support_Hlawka330_advB2Span2Cap64p28_12 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p28_12.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p28_12_0_valid : leaf_Hlawka330_advB2Span2Cap64p28_12_0.Valid model_Hlawka330_advB2Span2Cap64p28_12 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p28_12) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p28_12_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p28_12 : tree_Hlawka330_advB2Span2Cap64p28_12.Valid model_Hlawka330_advB2Span2Cap64p28_12 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p28_12_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p28_12 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p28_12.orders model_Hlawka330_advB2Span2Cap64p28_12.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p28_12,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p28_12.orders model_Hlawka330_advB2Span2Cap64p28_12.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p28_12.orders model_Hlawka330_advB2Span2Cap64p28_12.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p28_12.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p28_12.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p28_12.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p28_12,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p28_12.signs i (model_Hlawka330_advB2Span2Cap64p28_12.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p28_12 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p28_12,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p28_12 valid_Hlawka330_advB2Span2Cap64p28_12

private def model_Hlawka330_advB2Span2Cap64p28_13 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 3571492071678669738985286839993206633729192142594928 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p28_13_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 14 144941519157708660736058481410944140723024884351917449723315435834721938105031998591850543188845795802689591003020319814861659529247593000461689815105100584332046065232975571629433320612989212942370948662198663385088 (-1061014348578430810017/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p28_13 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p28_13_0

private theorem support_Hlawka330_advB2Span2Cap64p28_13 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p28_13.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p28_13_0_valid : leaf_Hlawka330_advB2Span2Cap64p28_13_0.Valid model_Hlawka330_advB2Span2Cap64p28_13 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p28_13) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p28_13_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p28_13 : tree_Hlawka330_advB2Span2Cap64p28_13.Valid model_Hlawka330_advB2Span2Cap64p28_13 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p28_13_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p28_13 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p28_13.orders model_Hlawka330_advB2Span2Cap64p28_13.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p28_13,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p28_13.orders model_Hlawka330_advB2Span2Cap64p28_13.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p28_13.orders model_Hlawka330_advB2Span2Cap64p28_13.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p28_13.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p28_13.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p28_13.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p28_13,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p28_13.signs i (model_Hlawka330_advB2Span2Cap64p28_13.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p28_13 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p28_13,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p28_13 valid_Hlawka330_advB2Span2Cap64p28_13

private def model_Hlawka330_advB2Span2Cap64p28_14 : ChartReplay 128 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 78668814692966736132689737454573431044011273162398597599531471716977655976564 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p28_14_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 2693614340844216791819881543758019380535232595237847536932702755615073928694788726167000704349874138094612716728647899000070066513508518910145948822039639430954726623394143126227615545375668687846834514271666378796412686848674146949232273455394816 (-1093291259497841039283/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p28_14 : ChartTree 3 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p28_14_0

private theorem support_Hlawka330_advB2Span2Cap64p28_14 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p28_14.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p28_14_0_valid : leaf_Hlawka330_advB2Span2Cap64p28_14_0.Valid model_Hlawka330_advB2Span2Cap64p28_14 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p28_14) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p28_14_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p28_14 : tree_Hlawka330_advB2Span2Cap64p28_14.Valid model_Hlawka330_advB2Span2Cap64p28_14 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p28_14_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p28_14 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p28_14.orders model_Hlawka330_advB2Span2Cap64p28_14.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p28_14,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p28_14.orders model_Hlawka330_advB2Span2Cap64p28_14.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p28_14.orders model_Hlawka330_advB2Span2Cap64p28_14.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p28_14.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p28_14.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p28_14.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p28_14,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p28_14.signs i (model_Hlawka330_advB2Span2Cap64p28_14.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p28_14 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p28_14,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p28_14 valid_Hlawka330_advB2Span2Cap64p28_14

private def model_Hlawka330_advB2Span2Cap64p28_15 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 2240295851676954478019221576524066970048707376977584 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p28_15_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 753305940890719796583551795278729599062938081628600325893378716352391380959579199114254862101315224033532234357214510209101263871396987373710528551122189797028475607608979490734914229082379859035397729638464343842132787397823176738 (-48843399312988818129/12500000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p28_15 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p28_15_0

private theorem support_Hlawka330_advB2Span2Cap64p28_15 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p28_15.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p28_15_0_valid : leaf_Hlawka330_advB2Span2Cap64p28_15_0.Valid model_Hlawka330_advB2Span2Cap64p28_15 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p28_15) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p28_15_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p28_15 : tree_Hlawka330_advB2Span2Cap64p28_15.Valid model_Hlawka330_advB2Span2Cap64p28_15 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p28_15_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p28_15 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p28_15.orders model_Hlawka330_advB2Span2Cap64p28_15.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p28_15,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p28_15.orders model_Hlawka330_advB2Span2Cap64p28_15.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p28_15.orders model_Hlawka330_advB2Span2Cap64p28_15.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p28_15.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p28_15.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p28_15.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p28_15,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p28_15.signs i (model_Hlawka330_advB2Span2Cap64p28_15.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p28_15 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p28_15,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p28_15 valid_Hlawka330_advB2Span2Cap64p28_15

private def model_Hlawka330_advB2Span2Cap64p28_16 : ChartReplay 128 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 68757013295427409424212578348233723165145146670080393958429300631144010789400 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p28_16_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 3295466718862815205815136838516343653667892291159719360490388541245952528617430001992539033280452261565513722417887136566089523011139634785268155615742114759512995030950891952341367252306402154591098556758924335739833387271598818390570032082489378 (-2002244124635032363383/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p28_16 : ChartTree 3 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p28_16_0

private theorem support_Hlawka330_advB2Span2Cap64p28_16 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p28_16.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p28_16_0_valid : leaf_Hlawka330_advB2Span2Cap64p28_16_0.Valid model_Hlawka330_advB2Span2Cap64p28_16 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p28_16) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p28_16_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p28_16 : tree_Hlawka330_advB2Span2Cap64p28_16.Valid model_Hlawka330_advB2Span2Cap64p28_16 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p28_16_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p28_16 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p28_16.orders model_Hlawka330_advB2Span2Cap64p28_16.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p28_16,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p28_16.orders model_Hlawka330_advB2Span2Cap64p28_16.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p28_16.orders model_Hlawka330_advB2Span2Cap64p28_16.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p28_16.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p28_16.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p28_16.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p28_16,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p28_16.signs i (model_Hlawka330_advB2Span2Cap64p28_16.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p28_16 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p28_16,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p28_16 valid_Hlawka330_advB2Span2Cap64p28_16
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (17/5 : ℝ)≤p) (hb : p≤(69/20 : ℝ))
    (i : Fin 17) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 17 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]]]
    let S : Fin 17 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,false,true],![false,false,true]],![![true,true,true],![false,false,true],![true,false,false]],![![true,true,true],![false,false,true],![false,false,false]],![![true,true,true],![false,false,false],![false,true,true]],![![true,true,true],![false,false,false],![false,true,false]],![![true,true,true],![false,false,false],![false,false,true]],![![true,true,true],![false,false,false],![false,false,false]],![![true,true,true],![false,false,false],![false,true,true]],![![true,true,true],![false,false,false],![false,false,true]],![![true,true,true],![false,false,false],![false,true,false]],![![true,true,true],![false,false,false],![false,false,false]],![![true,true,true],![false,false,false],![true,false,true]],![![true,true,true],![false,false,false],![true,false,false]],![![true,true,true],![false,false,false],![false,false,true]],![![true,true,true],![false,false,false],![false,false,false]],![![true,true,true],![false,false,false],![true,false,true]],![![true,true,true],![false,false,false],![false,false,true]]]
    OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p28_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p28_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p28_2 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p28_3 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p28_4 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p28_5 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p28_6 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p28_7 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p28_8 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p28_9 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p28_10 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p28_11 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p28_12 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p28_13 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p28_14 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p28_15 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p28_16 p ha hb X h

#print axioms solution
