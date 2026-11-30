-- Prove2me | solution 1 for Hlawka330.advB2Span2Cap64p15
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:31:01.238754+00:00
-- url     : https://prove2.me/submissions/b1329817-6407-44aa-aa75-17ae61276229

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
private def cap_Hlawka330_advB2Span2Cap64p15_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5395607/100000000:ℚ),(5395607/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p15_0_0_valid : cap_Hlawka330_advB2Span2Cap64p15_0_0.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p15_0_0) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p15_0_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4139106125491/5000000000000:ℚ),(19915681/50000000:ℚ),(1268841/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p15_0_1_valid : cap_Hlawka330_advB2Span2Cap64p15_0_1.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p15_0_1) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p15_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5653371/25000000:ℚ),(5395607/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p15_0_2_valid : cap_Hlawka330_advB2Span2Cap64p15_0_2.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p15_0_2) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p15_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4139106125491/5000000000000:ℚ),(1268841/25000000:ℚ),(19915681/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p15_0_3_valid : cap_Hlawka330_advB2Span2Cap64p15_0_3.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p15_0_3) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p15_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3355939925491/5000000000000:ℚ),(38116687/100000000:ℚ),(38116687/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p15_0_4_valid : cap_Hlawka330_advB2Span2Cap64p15_0_4.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p15_0_4) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p15_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5653371/25000000:ℚ),(5653371/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p15_0_5_valid : cap_Hlawka330_advB2Span2Cap64p15_0_5.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p15_0_5) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p15_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(827821228489/1000000000000:ℚ),(863841/4000000:ℚ),(19915681/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p15_0_6_valid : cap_Hlawka330_advB2Span2Cap64p15_0_6.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p15_0_6) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB2Span2Cap64p15_0 : ChartReplay 128 37 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![true,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 53626038351523362261824421525153517597681355127047763333369476366739960036094723147323499869320104413257233040759311146502987766561693827708880744949020695248923411747971612298734482493625447124292598066619567997838816294883813938950954553471156190279490803171303565830614415820111345226798354619776478616009783567720267192071251315673333406467724245615731314787092837293141828338091095360145052846889178974853340641899747389841230764278807032675100731048211874450247690403245920641653804328418385843031967905043717196554846085379951036894794249142465434512353985172105170990765022868030174078716187591638905140126312024801094626910598999308529516268806904582235082995660754622213880839353554287379255395374410835404206965729460842863848123736799463143411308606106069360889303013844368057348414148287228982252501751925458742204546828872873596530762798750271347626664287357076671463705648943903816160033578490157783258848926786147758992387805824027666416275 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p15_0_0,cap_Hlawka330_advB2Span2Cap64p15_0_1,cap_Hlawka330_advB2Span2Cap64p15_0_2,cap_Hlawka330_advB2Span2Cap64p15_0_3,cap_Hlawka330_advB2Span2Cap64p15_0_4,cap_Hlawka330_advB2Span2Cap64p15_0_5,cap_Hlawka330_advB2Span2Cap64p15_0_6]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p15_0_0 : ReplayLeaf 37 7 := (decodeReplayLeaf 15 714014613595505846894899019756940965023767729354220186542064567648921206990718911905740346752628085745958007554407634118378249147923377825156360616438030700595569966445064247942007875340694609601144582314413511356553739709037576448 (-1085279147082534789447/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p15_0_1 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 3549688441733683799109936009832683833209681734688929480241479105370130821084469171266627471549511321986115944178353821792764121039863691757035322923463491136891800911572034250930408009250335820255628627681811031494033828379249435372769145585729666 (-43527239559619310151/10000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p15_0_2 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 3464880049916395253657697200598944548818393160605079558060381963193460957362347052110541560660199588652972943202427927101414289429635497244357716917641161478252508400268691402521997711877271740730102423352461624692043181456400058201249022785065090 (-108134454640028493/25000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p15_0_3 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 159147454707976811475855485354552816848921518754051029144400167405012864315269955583162644219079734742420669906074174978967623009799656998658694900338292816268023768148491719256644173690043915892091416266386902486774357124570515163962892654743682 (-1102988093110721574771/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p15_0_4 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 504825189081744699052057573446841039846022379379813809586436933814285816445563547655461782143512954920181713724789155528272947521950354186327286349135613095855760730789418871764833528471221502030109999941680785969250483904180647663593944989802626 (-543938659510405772091/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p15_0_5 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 1887418941432544906571612903529768068228396714482074915038732954992850215706387685054416321181930724308585498354838091762932108798147977816821227591852051858445787092269101149549762457967511449848461056274104310886411810326904165121332369022472322 (-2160685581526202592057/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p15_0_6 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 642912943690665712632297006277021341763671042697702655358845558150892802292338288681854493375528588912982390507705163136980030148279509770253549614813590804102855624315798991336565576756319044980373684954703107660030468478823744353399936685703298 (-2173651473027857492583/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p15_0_7 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 3718658454015203667308350534341075008956024978555992674528172777015573459424518311619186157208075479682133440329662604174435161151996682147482616741017144703577112286256433650706761633673519371734701214361286393759927426006888212259578821538979970 (-2141514407211144969693/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p15_0_8 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 3567797362399090699874803085634747911795055921675765300273562467038414892726438450463757529091574745342116662632604623789486815904557742977036945799680869502426181055388688599053728450533193328652312477086684065586725153283472195828058627664257154 (-2174245575811995873993/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p15_0_9 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 2845204486069611967154995138004588339981506004537599494909342879776432473827779670507505034329526543215850648334737667901388689099322950333439626137197315092796991944625891086921831572644577946677413311268348593514424965198172822328416202613014658 (-429845715821150874987/100000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p15_0 : ChartTree 37 7 :=
  .split 0 true
    (.split 1 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p15_0_0)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p15_0_1))
        (.split 0 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p15_0_2)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p15_0_3)))
      (.split 1 false
        (.leaf leaf_Hlawka330_advB2Span2Cap64p15_0_4)
        (.split 0 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p15_0_5)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p15_0_6))))
    (.split 1 true
      (.split 0 false
        (.leaf leaf_Hlawka330_advB2Span2Cap64p15_0_7)
        (.leaf leaf_Hlawka330_advB2Span2Cap64p15_0_8))
      (.leaf leaf_Hlawka330_advB2Span2Cap64p15_0_9))

private theorem support_Hlawka330_advB2Span2Cap64p15_0 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p15_0.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p15_0_0_valid : leaf_Hlawka330_advB2Span2Cap64p15_0_0.Valid model_Hlawka330_advB2Span2Cap64p15_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p15_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p15_0_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p15_0_1_valid : leaf_Hlawka330_advB2Span2Cap64p15_0_1.Valid model_Hlawka330_advB2Span2Cap64p15_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p15_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p15_0_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p15_0_2_valid : leaf_Hlawka330_advB2Span2Cap64p15_0_2.Valid model_Hlawka330_advB2Span2Cap64p15_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p15_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p15_0_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p15_0_3_valid : leaf_Hlawka330_advB2Span2Cap64p15_0_3.Valid model_Hlawka330_advB2Span2Cap64p15_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p15_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p15_0_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p15_0_4_valid : leaf_Hlawka330_advB2Span2Cap64p15_0_4.Valid model_Hlawka330_advB2Span2Cap64p15_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p15_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p15_0_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p15_0_5_valid : leaf_Hlawka330_advB2Span2Cap64p15_0_5.Valid model_Hlawka330_advB2Span2Cap64p15_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p15_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p15_0_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p15_0_6_valid : leaf_Hlawka330_advB2Span2Cap64p15_0_6.Valid model_Hlawka330_advB2Span2Cap64p15_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p15_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p15_0_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p15_0_7_valid : leaf_Hlawka330_advB2Span2Cap64p15_0_7.Valid model_Hlawka330_advB2Span2Cap64p15_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p15_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p15_0_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p15_0_8_valid : leaf_Hlawka330_advB2Span2Cap64p15_0_8.Valid model_Hlawka330_advB2Span2Cap64p15_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p15_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p15_0_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p15_0_9_valid : leaf_Hlawka330_advB2Span2Cap64p15_0_9.Valid model_Hlawka330_advB2Span2Cap64p15_0 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p15_0) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p15_0_9 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p15_0 : tree_Hlawka330_advB2Span2Cap64p15_0.Valid model_Hlawka330_advB2Span2Cap64p15_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p15_0_0_valid,leaf_Hlawka330_advB2Span2Cap64p15_0_1_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p15_0_2_valid,leaf_Hlawka330_advB2Span2Cap64p15_0_3_valid⟩⟩,⟨leaf_Hlawka330_advB2Span2Cap64p15_0_4_valid,⟨leaf_Hlawka330_advB2Span2Cap64p15_0_5_valid,leaf_Hlawka330_advB2Span2Cap64p15_0_6_valid⟩⟩⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p15_0_7_valid,leaf_Hlawka330_advB2Span2Cap64p15_0_8_valid⟩,leaf_Hlawka330_advB2Span2Cap64p15_0_9_valid⟩⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p15_0 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![true,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p15_0.orders model_Hlawka330_advB2Span2Cap64p15_0.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p15_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p15_0.orders model_Hlawka330_advB2Span2Cap64p15_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p15_0.orders model_Hlawka330_advB2Span2Cap64p15_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p15_0.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p15_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p15_0_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p15_0_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p15_0_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p15_0_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p15_0_5_valid
    · exact cap_Hlawka330_advB2Span2Cap64p15_0_6_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p15_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p15_0.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p15_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p15_0.signs i (model_Hlawka330_advB2Span2Cap64p15_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p15_0 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p15_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p15_0 valid_Hlawka330_advB2Span2Cap64p15_0
private def model_Hlawka330_advB2Span2Cap64p15_1 : ChartReplay 128 36 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![true,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 28451897756369496917585889636501808933878955556797807472803029716624922127102333248203231356753899047304195722267932926599861960435049351449749215892028397426949396694216767297076742852707949941238295016701475512849092043253594013629130914186146800019773480625450199528847897903472067342936810078977558911925904111702745229994458427331094166454781267778663976267710044675912575890569065326671442476425845759686714078337978800796498137181342569774624519973122749102902214127222355769543419368839865309372113726316837759431789176685715876329036208745636866789533279233196082525249987802003219854870813436190774463211555440831936433236165925392140409024976055269594595416112154382239802272041085166219505456019904206837937627736025223536877914621681291850348676865962638286980259323521001434584879396104359831180725722132297918565515424483158757771367324215984035940650267365694637786952378242435611015126120136803838784141559000056887 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p15_0_0,cap_Hlawka330_advB2Span2Cap64p15_0_1,cap_Hlawka330_advB2Span2Cap64p15_0_3,cap_Hlawka330_advB2Span2Cap64p15_0_2,cap_Hlawka330_advB2Span2Cap64p15_0_4,cap_Hlawka330_advB2Span2Cap64p15_0_5,cap_Hlawka330_advB2Span2Cap64p15_0_6]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p15_1_0 : ReplayLeaf 36 7 := (decodeReplayLeaf 15 707625729247371062101214252792075361569227642417554601323715951036521412820176509471465806780511795630697578569816279219065602994684521957749835221167635256726764610217115248386252638155938758095955949067908211087234823688062140672 (-542202370795919069991/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p15_1_1 : ReplayLeaf 36 7 := (decodeReplayLeaf 16 3541385174901933942340200718231129060944954851087710208782450515664972105338148710745942464187683574398425219369115509669214938303260465613833877223376209746239085002102069529775284263184101695999806149096715299545696395705961524737701706047791234 (-33984725805225065073/7812500000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p15_1_2 : ReplayLeaf 36 7 := (decodeReplayLeaf 16 3463501958871025063786692145368299706127036761645893356100328453500259212299553598848485709077874030012359624615726987624730930481968439742731710745779674601798745606383294982743518009517381130123791466597948977357610537314247386543054070903857282 (-108085712897776197/25000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p15_1_3 : ReplayLeaf 36 7 := (decodeReplayLeaf 15 34526009849140797364398329127670880612865930211066546829364430971075236661458886718138867592789208929317718897829137666039726481087101465177238579038670150170718193720123457022564396441261469200117633624576281097275749005254934785 (-2205242913491300609937/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p15_1_4 : ReplayLeaf 36 7 := (decodeReplayLeaf 16 3721387938001281453008324986828623678163971936315984741398240553571144118361954661669320860077794728750035098480144661685384642786853137877965235311251480486863627946754349548555789340674047602386338370032093454550085705019070571406945490343886978 (-10715431094995022163/2500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p15_1_5 : ReplayLeaf 36 7 := (decodeReplayLeaf 16 3485398363828171031205768735934877180769295102722851609200850170663348008632547630131728440868197925964860363723430006707372833908516417649170694574404082589049370621651697145372799291143695888831381980791354268679064205509692970251299298334093442 (-272830468180494654993/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p15_1_6 : ReplayLeaf 36 7 := (decodeReplayLeaf 16 531933949664755474500476685933744368291127148497843911008557283321931809465037170095465272500328900837743592995339819298239088678510533825321098090850719968705549236384989832287651344251554801897333230943413249104401438970334480750213685122420866 (-271498765974547962777/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p15_1_7 : ReplayLeaf 36 7 := (decodeReplayLeaf 16 1381312400327149481674847349594622796279956534608991868229388939973611599376760522880092816927477777852554788014643552329619001822705069370938988569035365249453865148902046246875744475062264311002543674742922915805336603676674970485074108193284226 (-2205921618081613803/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p15_1_8 : ReplayLeaf 36 7 := (decodeReplayLeaf 16 1964867929070444640652109802960713293754128705138873725867162969600291434567370751659582264818565778988049529178480075459996191970457771499043573834971668597317759472629112539601266627701933697524749339033067545041413803411095489210074665716162690 (-2169223483645486430601/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p15_1 : ChartTree 36 7 :=
  .split 1 true
    (.split 0 true
      (.split 0 false
        (.split 1 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p15_1_0)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p15_1_1))
        (.split 1 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p15_1_2)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p15_1_3)))
      (.split 0 false
        (.leaf leaf_Hlawka330_advB2Span2Cap64p15_1_4)
        (.leaf leaf_Hlawka330_advB2Span2Cap64p15_1_5)))
    (.split 0 true
      (.split 1 false
        (.leaf leaf_Hlawka330_advB2Span2Cap64p15_1_6)
        (.leaf leaf_Hlawka330_advB2Span2Cap64p15_1_7))
      (.leaf leaf_Hlawka330_advB2Span2Cap64p15_1_8))

private theorem support_Hlawka330_advB2Span2Cap64p15_1 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p15_1.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p15_1_0_valid : leaf_Hlawka330_advB2Span2Cap64p15_1_0.Valid model_Hlawka330_advB2Span2Cap64p15_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p15_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p15_1_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p15_1_1_valid : leaf_Hlawka330_advB2Span2Cap64p15_1_1.Valid model_Hlawka330_advB2Span2Cap64p15_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p15_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p15_1_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p15_1_2_valid : leaf_Hlawka330_advB2Span2Cap64p15_1_2.Valid model_Hlawka330_advB2Span2Cap64p15_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p15_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p15_1_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p15_1_3_valid : leaf_Hlawka330_advB2Span2Cap64p15_1_3.Valid model_Hlawka330_advB2Span2Cap64p15_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p15_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p15_1_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p15_1_4_valid : leaf_Hlawka330_advB2Span2Cap64p15_1_4.Valid model_Hlawka330_advB2Span2Cap64p15_1 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p15_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p15_1_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p15_1_5_valid : leaf_Hlawka330_advB2Span2Cap64p15_1_5.Valid model_Hlawka330_advB2Span2Cap64p15_1 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p15_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p15_1_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p15_1_6_valid : leaf_Hlawka330_advB2Span2Cap64p15_1_6.Valid model_Hlawka330_advB2Span2Cap64p15_1 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p15_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p15_1_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p15_1_7_valid : leaf_Hlawka330_advB2Span2Cap64p15_1_7.Valid model_Hlawka330_advB2Span2Cap64p15_1 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p15_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p15_1_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p15_1_8_valid : leaf_Hlawka330_advB2Span2Cap64p15_1_8.Valid model_Hlawka330_advB2Span2Cap64p15_1 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p15_1) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p15_1_8 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p15_1 : tree_Hlawka330_advB2Span2Cap64p15_1.Valid model_Hlawka330_advB2Span2Cap64p15_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p15_1_0_valid,leaf_Hlawka330_advB2Span2Cap64p15_1_1_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p15_1_2_valid,leaf_Hlawka330_advB2Span2Cap64p15_1_3_valid⟩⟩,⟨leaf_Hlawka330_advB2Span2Cap64p15_1_4_valid,leaf_Hlawka330_advB2Span2Cap64p15_1_5_valid⟩⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p15_1_6_valid,leaf_Hlawka330_advB2Span2Cap64p15_1_7_valid⟩,leaf_Hlawka330_advB2Span2Cap64p15_1_8_valid⟩⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p15_1 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![true,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p15_1.orders model_Hlawka330_advB2Span2Cap64p15_1.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p15_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p15_1.orders model_Hlawka330_advB2Span2Cap64p15_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p15_1.orders model_Hlawka330_advB2Span2Cap64p15_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p15_1.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p15_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p15_0_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p15_0_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p15_0_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p15_0_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p15_0_5_valid
    · exact cap_Hlawka330_advB2Span2Cap64p15_0_6_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p15_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p15_1.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p15_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p15_1.signs i (model_Hlawka330_advB2Span2Cap64p15_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p15_1 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p15_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p15_1 valid_Hlawka330_advB2Span2Cap64p15_1
private def cap_Hlawka330_advB2Span2Cap64p15_2_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5395607/100000000:ℚ),(5653371/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p15_2_4_valid : cap_Hlawka330_advB2Span2Cap64p15_2_4.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p15_2_4) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p15_2_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(827821228489/1000000000000:ℚ),(19915681/50000000:ℚ),(863841/4000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p15_2_5_valid : cap_Hlawka330_advB2Span2Cap64p15_2_5.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p15_2_5) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p15_2_8 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3630906925491/5000000000000:ℚ),(27118007/100000000:ℚ),(38116687/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p15_2_8_valid : cap_Hlawka330_advB2Span2Cap64p15_2_8.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p15_2_8) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(3760177059773/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(3760177059773/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p15_2_9 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(582070203489/1000000000000:ℚ),(24557683/50000000:ℚ),(6788577/20000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p15_2_9_valid : cap_Hlawka330_advB2Span2Cap64p15_2_9.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p15_2_9) (p:=(17/5:ℚ)) (caps:=![⟨(3760177059773/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(3760177059773/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB2Span2Cap64p15_2 : ChartReplay 128 133 10 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![true,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 42447275137494972388294025935792635803851267723647124437143001226194198257965785188307686898868572628071322726337165518476834871305520446192339872327573507926306003441973706919372201812412723383551660766736695264710542931837287445711056616227462835255499320510286245292879238192984760382016119846605603286743431103294998226174215936866223671114550067728802521162841165010773076169063265992856198605520036385054821583445229815604700882333638804654489271245827084202232829768321158893008240079861077238626950442738260267578131098395861954915844281523608541335246129355530245498279169711953585676463699727009029814668480603081061562860305614740198253848897411375587824562582921371165390540515795082889503759971626878958170366675287559274194595062876452125623982366745850004823584495183709152559572640566610781184813223344779905638434569331011950691862321680635106944422857793632899461490441542483609332848528952984460789318232209906999096089117902547459714217674503201014077762432720610898832337539515822067598770287955267624832872787586519203656894393913526690541749727326893588587661746713558977795739683379997586627492782194598359285667569196379410412243120134907021420287817943244427044315583188599751907225492126558337620326088543971164828268413932836561642286894469820698911272527084139673954720343220633910091329661993160976855187778045758423856684634608352879495535691456467357095864025491277490084685639099703968615392212899972917801561515403619928873617494385742490074557308723625812250832911538893880733633425330992465792479716685583076992217597254738780487650999001887210119951991035641180434977507695924525919952516770646618597758113092997398267823573670429498412364446354806312260676707795854509297240805009648189182502121828628878396005102187268745336081946030017049378695572444138704581822546317183952543268881577744630017038583459729995950384857210894331403566415493906001634246919514167833888636370005947642558427063829675454944127432827179877535584580588341553038956588026939702351449214594704570545818216197897365982282986393081141655027181948936077318166947059408380597751228639384982420664658800733701588256830987929135872475949031366745588653523525504588978636994864015719608035204026380678026025051913350376465565416388186717583098348396582175761075931758619387234740481376812132371077865648333999521402753842386499067061681110200137429360851975064731343477404255083433157275097656779938763523995387771552130175432572881250253480443675717862383405150214434549769311839806098432163719664755997788221986841019904921324231072951845513524832250514616922800060739340890011296434825843331525568760053160354765010978814322253049859258052655764974825285558642313343131193540092902868499442043308622291086291765103445513741986613559187005201941404873033622459074077226351556341755571080168600098355037065665711338480878543329939874170886926252264511981133626099010357535978241872865476891084125411165239548349321640790224372024560170190561801228724343645540763889080915052416863660783487849279468403885908869219414932646007584449631766192117947847399576836752743012823703916349776101180034937338723317337012387198893300354654086003768128662423532862818051782284937654905609236029312524893239197717232105719062414676347783638618624106370781611463929389530846566261259874380214397485222333763636257733752797553252130810846078210622428065855406201566277057865159107724846746178474345648246123604192195596982361748822539183321299552919 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p15_0_0,cap_Hlawka330_advB2Span2Cap64p15_0_1,cap_Hlawka330_advB2Span2Cap64p15_0_3,cap_Hlawka330_advB2Span2Cap64p15_0_4,cap_Hlawka330_advB2Span2Cap64p15_2_4,cap_Hlawka330_advB2Span2Cap64p15_2_5,cap_Hlawka330_advB2Span2Cap64p15_0_2,cap_Hlawka330_advB2Span2Cap64p15_0_6,cap_Hlawka330_advB2Span2Cap64p15_2_8,cap_Hlawka330_advB2Span2Cap64p15_2_9]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p15_2_0 : ReplayLeaf 133 10 := (decodeReplayLeaf 16 133251960188574120917775387416380903281292741288831375430699777615894760574831626290946561712453584514189526884993997785061631638810444669408301628324280763874965662245155482850991939446501886726052734804051950133930453417854054340337943676899584 (-1087102835317921840341/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p15_2_1 : ReplayLeaf 133 10 := (decodeReplayLeaf 16 1949460830549991294078343765646390448230649737905389781067870022524597421296445124105671665391584526189563137705535708185357829501567106806837704990043128584550135578917639950987940645190363397226063182453973274698163354203257246747098893675593984 (-547168849282828050093/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p15_2_2 : ReplayLeaf 133 10 := (decodeReplayLeaf 16 2368781705183298310718435190657417297784249095792094708953561700481627717812532274146437198317491084230996549192048601129107709706384264218082762875389779910210556121058240564531137011162591996570169569893006643893480317447285932982239359143444736 (-42983702483333901/10000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p15_2_3 : ReplayLeaf 133 10 := (decodeReplayLeaf 16 1194714215592674566992080251065644038174237006035003373116596862828479748139802518525160683710468702866909485198905967006548074140475611850145459551851082628363398775991674944367965617163746059179295492170306530466582562884056342670904363164127488 (-54926351723915876139/12500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p15_2_4 : ReplayLeaf 133 10 := (decodeReplayLeaf 16 1272769367417613681333970099720616450404184700453988487041469451562016070388785363924372311206022073191697702793173015654306370962211934523479799512547312061002897245871337241285254728515453719173865713858042936269398477790158223520495451678114048 (-27092278664623020111/6250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p15_2_5 : ReplayLeaf 133 10 := (decodeReplayLeaf 16 1939946485596870064865355969570431769466245475650348838395801530759258454050054230426019099595398174065680713493710632958610042764812092981811542339731357324523138577536099556875714011255846614580706137880368580370267123095100287007830562168348802 (-2199641211277657843341/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p15_2_6 : ReplayLeaf 133 10 := (decodeReplayLeaf 16 151693265745302049215153409108357908107145044529607762112746601920581871816928735602320890156783191999404315089007623515783551140963972517928014634279992221381203944226543893271737700356046417480470995203030371941427151264530184114320635444879617 (-1102179172548136333791/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p15_2_7 : ReplayLeaf 133 10 := (decodeReplayLeaf 16 582701216159593799504683964960396202490196550566036365994771040220243621118684342552950313996773407147098655183873387806968829205583310439111004761022346990994619506328353852779801259701121539504809060539642909969725441815827943637165431516168321 (-1070143718536270329807/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p15_2_8 : ReplayLeaf 133 10 := (decodeReplayLeaf 16 1580450567610595862530253776919740115487635466835784879838289783378750377506265215086897930191276289155458065035139645899605889239231057753099166261669197632879109318879527237479414289073423276435506099271491443252154101322966518883862642904301827 (-434430651110898560721/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p15_2_9 : ReplayLeaf 133 10 := (decodeReplayLeaf 16 621418416837758005737181710527785732717767599255498401112321679499727232872602915625782991841992202250044389336327011581246162237030804301198953364744973034480052409243099136630545100930973087567860265315861671678213103009459707968831854516666497 (-10910104742758628583/2500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p15_2_10 : ReplayLeaf 133 10 := (decodeReplayLeaf 16 973754528279795370602077719781287589175526301979120093678362222797946286070002630540911912385633478064187712143166606067066652178256945016365032191080797929093616183505346147095663726868605173649768238915920052520989305717255134253787761497075971 (-137592242639911122483/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p15_2_11 : ReplayLeaf 133 10 := (decodeReplayLeaf 16 1499367798623022775759448000929111425627312313155936665768639996391026134934870924751378058717233812651210048406449319336407712931239480596382167649566614799000313798933204757737942833271510349237676206814256579552571922810104143135994417185857795 (-545099736446782197861/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p15_2_12 : ReplayLeaf 133 10 := (decodeReplayLeaf 16 391541197910431396526602845718636758936707278960838111819906123183905406593602837895760378310573228819004285546720776533740667862071337323425833755943119428283877144709740743684353049851308547634626635936261235162708973016071682999113924137173121 (-217968495114134757747/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p15_2_13 : ReplayLeaf 133 10 := (decodeReplayLeaf 16 1162242522073501646374308713918316125407128936165083971264901004040061884199899922908357871852843899261152480207674038117265670256866851949019440223819273302205839825896267504146230884253018202326977566847971586837126881403002971339087914712813827 (-1097657405027881339557/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p15_2_14 : ReplayLeaf 133 10 := (decodeReplayLeaf 16 1502025236796907672055229628576663163240929396381669833663432346841242178993913386333600456105040060626025887457398153160352352207487607108978994618824753826833035180901560133845722815323897925835973861538123628737847826507766036042622963608068355 (-2180433406781096202003/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p15_2_15 : ReplayLeaf 133 10 := (decodeReplayLeaf 16 175225834743915206072002563769399857594551757669727888247503445544760276015733489757866957461758686122813363333813510621008237321715199604616091977574619576808141537222593881213647504820999418473354063928550476411132784342638620878944732599849222 (-1102065694913686255323/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p15_2_16 : ReplayLeaf 133 10 := (decodeReplayLeaf 16 1668393863900867590793395925894840519623356457497402785033686684184875669303777923598631723316199112519822423031978704006998002558554088093960377051967871571731232966410077632398023513752586336819501941978643691790182194768488116364551589912314119 (-1086848987528988610839/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p15_2_17 : ReplayLeaf 133 10 := (decodeReplayLeaf 16 1906005875382609699425253850975709828068086860504394395825424796160171465312052068588195546615747971281396661967543505001164625640852728097474635761203753649027386014748930184738161847766086106979595769135141167239106659306546754827937929904185600 (-2205395802218663626221/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p15_2_18 : ReplayLeaf 133 10 := (decodeReplayLeaf 16 464625449163383142092604530549383147435164655566022822698298394562247628763893881256217179781220948724994755133905382990148675818384639066989866549835334035219496952432761696903989400186376269447730349226106906390180654873366002569580600991678721 (-1089699677854354672017/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p15_2_19 : ReplayLeaf 133 10 := (decodeReplayLeaf 16 708520918183133678578112213166335853046233531967130610650935634634916686793302215900961508056175098267184745277404477635782286631333076770939313883840708276227443733155023946216999570464669881720408916069238327317926097339056146218415470378873089 (-437939860788154837533/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p15_2_20 : ReplayLeaf 133 10 := (decodeReplayLeaf 16 504821802980665625584428774236818127008121562326902781015727502755417337992114783816877339684455903008714920059567567818288684116878725112326453638224990990680579822541413495272947584849501521738947857055102476504486119999808898051117232175714560 (-2182362008003544732651/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p15_2_21 : ReplayLeaf 133 10 := (decodeReplayLeaf 16 1170553003905242621023820248722817974156890469090568507756505142079566261316507479058901564240439259980755255379215655484259445702618021913518212141728165829191951984972417813449180959693385310129390408788740284463304294963036998854464916798832896 (-549262923359225642601/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p15_2_22 : ReplayLeaf 133 10 := (decodeReplayLeaf 16 356552849881473413678903224171600587409378022641281689647780859138478131149666864597180499273028665202332318047741358378752687615244082881004132716755856652540355846177726386919763495208194920460480237260746391029885178233807543328343305884606721 (-548710034625633316317/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p15_2_23 : ReplayLeaf 133 10 := (decodeReplayLeaf 16 2064042974734275096854934713334129115864579243488624600415313456131741552045172242555781591439711197072442303286245597374216043754990749253671316132112400540481962445926772558245125638471553352448549846951093712080598766712071680166374205137047682 (-218248710918283433451/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p15_2_24 : ReplayLeaf 133 10 := (decodeReplayLeaf 16 778363472544450637641273281734215690146740674857144571149733668230805361956282293410907905916948005614224180181519155947951541680412106294520421762800915525396147173278762835639192123064584392417116980253101718705165986364148600983726982603608323 (-2197717336795144227723/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p15_2_25 : ReplayLeaf 133 10 := (decodeReplayLeaf 16 532065174105040216539786575860935060029854020120834994460864641600456826320313603839734862819321847853259348030851496620510333046042247857129689186219158406422593366076915395002902107731191073399179525537356948197545979867181454594030042599379074 (-109290502286285459733/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p15_2_26 : ReplayLeaf 133 10 := (decodeReplayLeaf 16 1052147482757781135263576081162697174014302445698396934431805219904327106832549168171254583251669257476887185905469778059083804730783264561430254957168628570139217638328742482277197337430359483528736837918373660881659819687015167004741989412053251 (-1098745747449544669563/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p15_2_27 : ReplayLeaf 133 10 := (decodeReplayLeaf 16 501346360926840918555027374675890288101569408028287441896890076451796880433616489764265988904491716949290738035609698801357374176767277990420305507140844824571830492897449562862940973770477582549539927868069260804270381755896200273504286323572996 (-137268190626007467/31250000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p15_2_28 : ReplayLeaf 133 10 := (decodeReplayLeaf 16 196902377553295581952209786384173394353421370255661718099052676400411835810646758449071263437457068876339145458958896327385904198307024132104795646337406047352409175118151440793423095090553881514880475970184343814646118950047851090426588237578500 (-1098539290748977793493/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p15_2_29 : ReplayLeaf 133 10 := (decodeReplayLeaf 16 384303198478197039424913954808077587813444247553473117045052726009414005469803998930389845095619638613703290965419470879381974073578966809586119958567556843881897287577302901280576134829686757933951200626936721060502640100164950709143207156732165 (-55106515467364068501/12500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p15_2_30 : ReplayLeaf 133 10 := (decodeReplayLeaf 16 452079241397811902349546415093766479912592873521129117947487935966468421197297617431619393025890422523120681659801441450600754114190840480661757550120525885733046086574054679971050065182616498806607356043107196643841151650155726424662509622538501 (-220471009671466672257/50000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p15_2 : ChartTree 133 10 :=
  .split 1 true
    (.split 0 true
      (.split 0 false
        (.split 1 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p15_2_0)
          (.split 2 false
            (.split 2 true
              (.leaf leaf_Hlawka330_advB2Span2Cap64p15_2_1)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p15_2_2))
            (.split 2 true
              (.leaf leaf_Hlawka330_advB2Span2Cap64p15_2_3)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p15_2_4))))
        (.split 1 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p15_2_5)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p15_2_6)))
      (.split 1 false
        (.split 0 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p15_2_7)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p15_2_8))
        (.split 2 false
          (.split 0 false
            (.leaf leaf_Hlawka330_advB2Span2Cap64p15_2_9)
            (.split 2 true
              (.leaf leaf_Hlawka330_advB2Span2Cap64p15_2_10)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p15_2_11)))
          (.split 0 false
            (.leaf leaf_Hlawka330_advB2Span2Cap64p15_2_12)
            (.split 2 true
              (.leaf leaf_Hlawka330_advB2Span2Cap64p15_2_13)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p15_2_14))))))
    (.split 1 false
      (.split 0 true
        (.leaf leaf_Hlawka330_advB2Span2Cap64p15_2_15)
        (.leaf leaf_Hlawka330_advB2Span2Cap64p15_2_16))
      (.split 2 true
        (.split 0 true
          (.split 2 false
            (.split 0 false
              (.leaf leaf_Hlawka330_advB2Span2Cap64p15_2_17)
              (.split 1 false
                (.leaf leaf_Hlawka330_advB2Span2Cap64p15_2_18)
                (.leaf leaf_Hlawka330_advB2Span2Cap64p15_2_19)))
            (.split 0 false
              (.split 1 false
                (.leaf leaf_Hlawka330_advB2Span2Cap64p15_2_20)
                (.leaf leaf_Hlawka330_advB2Span2Cap64p15_2_21))
              (.leaf leaf_Hlawka330_advB2Span2Cap64p15_2_22)))
          (.split 2 false
            (.split 0 false
              (.leaf leaf_Hlawka330_advB2Span2Cap64p15_2_23)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p15_2_24))
            (.split 0 false
              (.leaf leaf_Hlawka330_advB2Span2Cap64p15_2_25)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p15_2_26))))
        (.split 0 false
          (.split 2 false
            (.leaf leaf_Hlawka330_advB2Span2Cap64p15_2_27)
            (.leaf leaf_Hlawka330_advB2Span2Cap64p15_2_28))
          (.split 2 false
            (.leaf leaf_Hlawka330_advB2Span2Cap64p15_2_29)
            (.leaf leaf_Hlawka330_advB2Span2Cap64p15_2_30)))))

private def supportIndex_Hlawka330_advB2Span2Cap64p15_2 {n : ℕ} (start : ℕ) (h : start+n≤133)
    (j : Fin n) : Fin 133 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_Hlawka330_advB2Span2Cap64p15_2_through64 : ∀ j : Fin 64, ((model_Hlawka330_advB2Span2Cap64p15_2.support (supportIndex_Hlawka330_advB2Span2Cap64p15_2 0 (by decide) j)).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem support_Hlawka330_advB2Span2Cap64p15_2_through128 : ∀ j : Fin 64, ((model_Hlawka330_advB2Span2Cap64p15_2.support (supportIndex_Hlawka330_advB2Span2Cap64p15_2 64 (by decide) j)).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem support_Hlawka330_advB2Span2Cap64p15_2_through133 : ∀ j : Fin 5, ((model_Hlawka330_advB2Span2Cap64p15_2.support (supportIndex_Hlawka330_advB2Span2Cap64p15_2 128 (by decide) j)).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem support_Hlawka330_advB2Span2Cap64p15_2 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p15_2.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_Hlawka330_advB2Span2Cap64p15_2 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_Hlawka330_advB2Span2Cap64p15_2_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_Hlawka330_advB2Span2Cap64p15_2 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_Hlawka330_advB2Span2Cap64p15_2_through128 a
    rwa [hEq] at hValid
  by_cases ht133 : j.val<133
  · let a : Fin 5 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_Hlawka330_advB2Span2Cap64p15_2 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_Hlawka330_advB2Span2Cap64p15_2_through133 a
    rwa [hEq] at hValid
  omega

private theorem leaf_Hlawka330_advB2Span2Cap64p15_2_0_valid : leaf_Hlawka330_advB2Span2Cap64p15_2_0.Valid model_Hlawka330_advB2Span2Cap64p15_2 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p15_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p15_2_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p15_2_1_valid : leaf_Hlawka330_advB2Span2Cap64p15_2_1.Valid model_Hlawka330_advB2Span2Cap64p15_2 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p15_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 2 true false) leaf_Hlawka330_advB2Span2Cap64p15_2_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p15_2_2_valid : leaf_Hlawka330_advB2Span2Cap64p15_2_2.Valid model_Hlawka330_advB2Span2Cap64p15_2 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p15_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p15_2_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p15_2_3_valid : leaf_Hlawka330_advB2Span2Cap64p15_2_3.Valid model_Hlawka330_advB2Span2Cap64p15_2 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p15_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true false) leaf_Hlawka330_advB2Span2Cap64p15_2_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p15_2_4_valid : leaf_Hlawka330_advB2Span2Cap64p15_2_4.Valid model_Hlawka330_advB2Span2Cap64p15_2 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p15_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p15_2_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p15_2_5_valid : leaf_Hlawka330_advB2Span2Cap64p15_2_5.Valid model_Hlawka330_advB2Span2Cap64p15_2 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p15_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p15_2_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p15_2_6_valid : leaf_Hlawka330_advB2Span2Cap64p15_2_6.Valid model_Hlawka330_advB2Span2Cap64p15_2 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p15_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p15_2_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p15_2_7_valid : leaf_Hlawka330_advB2Span2Cap64p15_2_7.Valid model_Hlawka330_advB2Span2Cap64p15_2 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p15_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p15_2_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p15_2_8_valid : leaf_Hlawka330_advB2Span2Cap64p15_2_8.Valid model_Hlawka330_advB2Span2Cap64p15_2 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p15_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p15_2_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p15_2_9_valid : leaf_Hlawka330_advB2Span2Cap64p15_2_9.Valid model_Hlawka330_advB2Span2Cap64p15_2 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p15_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p15_2_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p15_2_10_valid : leaf_Hlawka330_advB2Span2Cap64p15_2_10.Valid model_Hlawka330_advB2Span2Cap64p15_2 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p15_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 2 true false) leaf_Hlawka330_advB2Span2Cap64p15_2_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p15_2_11_valid : leaf_Hlawka330_advB2Span2Cap64p15_2_11.Valid model_Hlawka330_advB2Span2Cap64p15_2 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p15_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p15_2_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p15_2_12_valid : leaf_Hlawka330_advB2Span2Cap64p15_2_12.Valid model_Hlawka330_advB2Span2Cap64p15_2 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p15_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p15_2_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p15_2_13_valid : leaf_Hlawka330_advB2Span2Cap64p15_2_13.Valid model_Hlawka330_advB2Span2Cap64p15_2 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p15_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 2 true false) leaf_Hlawka330_advB2Span2Cap64p15_2_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p15_2_14_valid : leaf_Hlawka330_advB2Span2Cap64p15_2_14.Valid model_Hlawka330_advB2Span2Cap64p15_2 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p15_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p15_2_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p15_2_15_valid : leaf_Hlawka330_advB2Span2Cap64p15_2_15.Valid model_Hlawka330_advB2Span2Cap64p15_2 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p15_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false false).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p15_2_15 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p15_2_16_valid : leaf_Hlawka330_advB2Span2Cap64p15_2_16.Valid model_Hlawka330_advB2Span2Cap64p15_2 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p15_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false false).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p15_2_16 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p15_2_17_valid : leaf_Hlawka330_advB2Span2Cap64p15_2_17.Valid model_Hlawka330_advB2Span2Cap64p15_2 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p15_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p15_2_17 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p15_2_18_valid : leaf_Hlawka330_advB2Span2Cap64p15_2_18.Valid model_Hlawka330_advB2Span2Cap64p15_2 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p15_2) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 0 false true).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p15_2_18 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p15_2_19_valid : leaf_Hlawka330_advB2Span2Cap64p15_2_19.Valid model_Hlawka330_advB2Span2Cap64p15_2 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p15_2) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 0 false true).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p15_2_19 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p15_2_20_valid : leaf_Hlawka330_advB2Span2Cap64p15_2_20.Valid model_Hlawka330_advB2Span2Cap64p15_2 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 2 false true).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p15_2) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 2 false true).bisect 0 false false).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p15_2_20 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p15_2_21_valid : leaf_Hlawka330_advB2Span2Cap64p15_2_21.Valid model_Hlawka330_advB2Span2Cap64p15_2 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 2 false true).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p15_2) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 2 false true).bisect 0 false false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p15_2_21 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p15_2_22_valid : leaf_Hlawka330_advB2Span2Cap64p15_2_22.Valid model_Hlawka330_advB2Span2Cap64p15_2 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 2 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p15_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 2 false true).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p15_2_22 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p15_2_23_valid : leaf_Hlawka330_advB2Span2Cap64p15_2_23.Valid model_Hlawka330_advB2Span2Cap64p15_2 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p15_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 2 false false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p15_2_23 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p15_2_24_valid : leaf_Hlawka330_advB2Span2Cap64p15_2_24.Valid model_Hlawka330_advB2Span2Cap64p15_2 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p15_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 2 false false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p15_2_24 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p15_2_25_valid : leaf_Hlawka330_advB2Span2Cap64p15_2_25.Valid model_Hlawka330_advB2Span2Cap64p15_2 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p15_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 2 false true).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p15_2_25 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p15_2_26_valid : leaf_Hlawka330_advB2Span2Cap64p15_2_26.Valid model_Hlawka330_advB2Span2Cap64p15_2 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 2 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p15_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 2 false true).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p15_2_26 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p15_2_27_valid : leaf_Hlawka330_advB2Span2Cap64p15_2_27.Valid model_Hlawka330_advB2Span2Cap64p15_2 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 true true).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p15_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 true true).bisect 0 false false).bisect 2 false false) leaf_Hlawka330_advB2Span2Cap64p15_2_27 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p15_2_28_valid : leaf_Hlawka330_advB2Span2Cap64p15_2_28.Valid model_Hlawka330_advB2Span2Cap64p15_2 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 true true).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p15_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 true true).bisect 0 false false).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p15_2_28 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p15_2_29_valid : leaf_Hlawka330_advB2Span2Cap64p15_2_29.Valid model_Hlawka330_advB2Span2Cap64p15_2 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 true true).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p15_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 true true).bisect 0 false true).bisect 2 false false) leaf_Hlawka330_advB2Span2Cap64p15_2_29 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p15_2_30_valid : leaf_Hlawka330_advB2Span2Cap64p15_2_30.Valid model_Hlawka330_advB2Span2Cap64p15_2 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 true true).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p15_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 true true).bisect 0 false true).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p15_2_30 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p15_2 : tree_Hlawka330_advB2Span2Cap64p15_2.Valid model_Hlawka330_advB2Span2Cap64p15_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p15_2_0_valid,⟨⟨leaf_Hlawka330_advB2Span2Cap64p15_2_1_valid,leaf_Hlawka330_advB2Span2Cap64p15_2_2_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p15_2_3_valid,leaf_Hlawka330_advB2Span2Cap64p15_2_4_valid⟩⟩⟩,⟨leaf_Hlawka330_advB2Span2Cap64p15_2_5_valid,leaf_Hlawka330_advB2Span2Cap64p15_2_6_valid⟩⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p15_2_7_valid,leaf_Hlawka330_advB2Span2Cap64p15_2_8_valid⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p15_2_9_valid,⟨leaf_Hlawka330_advB2Span2Cap64p15_2_10_valid,leaf_Hlawka330_advB2Span2Cap64p15_2_11_valid⟩⟩,⟨leaf_Hlawka330_advB2Span2Cap64p15_2_12_valid,⟨leaf_Hlawka330_advB2Span2Cap64p15_2_13_valid,leaf_Hlawka330_advB2Span2Cap64p15_2_14_valid⟩⟩⟩⟩⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p15_2_15_valid,leaf_Hlawka330_advB2Span2Cap64p15_2_16_valid⟩,⟨⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p15_2_17_valid,⟨leaf_Hlawka330_advB2Span2Cap64p15_2_18_valid,leaf_Hlawka330_advB2Span2Cap64p15_2_19_valid⟩⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p15_2_20_valid,leaf_Hlawka330_advB2Span2Cap64p15_2_21_valid⟩,leaf_Hlawka330_advB2Span2Cap64p15_2_22_valid⟩⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p15_2_23_valid,leaf_Hlawka330_advB2Span2Cap64p15_2_24_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p15_2_25_valid,leaf_Hlawka330_advB2Span2Cap64p15_2_26_valid⟩⟩⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p15_2_27_valid,leaf_Hlawka330_advB2Span2Cap64p15_2_28_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p15_2_29_valid,leaf_Hlawka330_advB2Span2Cap64p15_2_30_valid⟩⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p15_2 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p15_2.orders model_Hlawka330_advB2Span2Cap64p15_2.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p15_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p15_2.orders model_Hlawka330_advB2Span2Cap64p15_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p15_2.orders model_Hlawka330_advB2Span2Cap64p15_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p15_2.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p15_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p15_0_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p15_0_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p15_0_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p15_2_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p15_2_5_valid
    · exact cap_Hlawka330_advB2Span2Cap64p15_0_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p15_0_6_valid
    · exact cap_Hlawka330_advB2Span2Cap64p15_2_8_valid
    · exact cap_Hlawka330_advB2Span2Cap64p15_2_9_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p15_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p15_2.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p15_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p15_2.signs i (model_Hlawka330_advB2Span2Cap64p15_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p15_2 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p15_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p15_2 valid_Hlawka330_advB2Span2Cap64p15_2
private def model_Hlawka330_advB2Span2Cap64p15_3 : ChartReplay 128 50 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![true,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 9416305020885409852083817741289510402502164256489813040825763494469882033704151606255849348490938493186919382472169375971095275610888261508754744282074466028256066986524472462145100959634235571702662160473360743853010116259766734515375078268012655332202013489485610879379128504924509610619721280175875755974326598813804535349239917596311818424383273034239225686384030032912532551255493187971043710937530867175841850107477749386559625977896063367828814385996872977722528292194372987213403079294160253149909604798154808567122531841655510187019274374349449572441645072392888923187540737997093547273357006734090551778939819136845653871265743684704279224208928591895567123840521691401805614307401442552983079383288833281441593180935812541006950102725587907076363505004687223097227330558234023595187566220506724121825418990172343313358527063987638697984974845487453943883854662387430127010527325896969372547191568796562245824382317006971599109360571573226035185528562755381764276175139055046947666486078759239680035053713811236177602699071435636384697048672004580817200267698897128714845880521433520306246815993397923033969303401904814511982156071209755537472410525067640709557015916473182811513221946413297459359240054981332285345269787560927511371254049788082932796647296506858868836007525090385240 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p15_0_0,cap_Hlawka330_advB2Span2Cap64p15_0_1,cap_Hlawka330_advB2Span2Cap64p15_0_3,cap_Hlawka330_advB2Span2Cap64p15_0_5,cap_Hlawka330_advB2Span2Cap64p15_0_4,cap_Hlawka330_advB2Span2Cap64p15_0_2,cap_Hlawka330_advB2Span2Cap64p15_0_6]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p15_3_0 : ReplayLeaf 50 7 := (decodeReplayLeaf 16 177672370914429545839405864642088249919020877546595707852618039707661426055358479727651643630656809273896772874967630473048408019604656298604835244908795603396799659453027302479175794410542377486095949627412316439066605055348552298696405400645888 (-543317856608442070263/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p15_3_1 : ReplayLeaf 50 7 := (decodeReplayLeaf 16 1369721672145333605964054984165821379157284020313734025962333651229165926277106044122000969929872878591709939811444519135603205246509296246991001718315624984793341196921596368098951573796407915021502921093245014380136950088281500630962458280263936 (-550890428105908160181/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p15_3_2 : ReplayLeaf 50 7 := (decodeReplayLeaf 16 2769180994892190880264094586106535012862977902235752266934281381348938474449938166345084506130214064170507736073637009939274375247125192746373380380370708956573628344794708997875781032910419323484306446537896219721328444389984688999565946301792386 (-2172622427394174930753/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p15_3_3 : ReplayLeaf 50 7 := (decodeReplayLeaf 16 155408313520876840013787495594215540102451597334034264174469006002500542950909266828268502427090284289993489223980342781086436100369292983596818663826204351497173922848272982623848211505396897246545692352122742999236013796608330088162794828558593 (-137850041046650369223/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p15_3_4 : ReplayLeaf 50 7 := (decodeReplayLeaf 16 528293474253716424390050149524327229252174764021278106019355641660562995065801667729678724960521370916029972336785700428026676726982494503684705862021937866996598623342815162875260072223831733679323604372886567996244558651846775676819349554069634 (-1092552767972523981657/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p15_3_5 : ReplayLeaf 50 7 := (decodeReplayLeaf 16 698813487327703757484114737582691040692324246316292782821254604124069257290531640201528856572763994781162823894057092316272017038855972670978724740738066673784739626494039182032518766066046846891276929700214698430770739065771907589840103961948290 (-548739087416930288001/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p15_3_6 : ReplayLeaf 50 7 := (decodeReplayLeaf 16 648810932691205078606748351390467635199421485995268790002042551044520503639714293392614002276385194907274776417386274684939188019778055242359152568589101548923352649411988492502789921987729767228734028332391741252001531288932709632913966338027650 (-34245027277265207133/7812500000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p15_3_7 : ReplayLeaf 50 7 := (decodeReplayLeaf 16 1784794240176954843458125651256663192856801108674282798245275451767418614197098858585246171905211141490462811090164805224643323268909669637121106177932233022265401974259000243897578215185916146795265134061256770233613645031167239614345500188426370 (-1081931939298581193597/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p15_3_8 : ReplayLeaf 50 7 := (decodeReplayLeaf 16 2227926672490870964732034953779067790595754073929298665216003432787711253676290261821008900379137841262461734693748867942564237581600922702794716819277220200137898683399157068706152433675461001871411502388624409712984881652119757776519429258686594 (-5433043303291186569/1250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p15_3_9 : ReplayLeaf 50 7 := (decodeReplayLeaf 16 1486480844901158120409684135837147405406938652288183587258436957284865373554072351437362626614873989959201169029776542107545786428162759827435054945472618250381061965355030360096287607680160180474794587345608046180669132942486400913534498215297154 (-1075270009030710409239/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p15_3_10 : ReplayLeaf 50 7 := (decodeReplayLeaf 16 990762992141395497674409083224267793832673464666925101373980246511503242286245227326423681073629764502466915489513447649082931247847017579201768766932800372502205768354921478546389764756047285073517617038804804490093228532575057434473543512563972 (-218087732061571338753/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p15_3_11 : ReplayLeaf 50 7 := (decodeReplayLeaf 16 2541456007857733767620882486330415294270536952930959056204601822972689996383086774808246223449762424119199434915684761372216141495265988410675292216608526749450090473121967830833194476398243709244027777618921348731916512270686277970621505264889986 (-1054323287531148230367/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p15_3_12 : ReplayLeaf 50 7 := (decodeReplayLeaf 16 1233913466829859585842790844614213072539299233081045743160485864323994583321303429390844334092523548282992693442763490985539507887865015368584158541560456052633267794077941412589783807646766091748616351039553905208307242100929234212953729982038146 (-2190269619550436546697/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p15_3 : ChartTree 50 7 :=
  .split 0 true
    (.split 1 true
      (.split 0 false
        (.split 1 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p15_3_0)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p15_3_1))
        (.split 1 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p15_3_2)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p15_3_3)))
      (.split 1 false
        (.leaf leaf_Hlawka330_advB2Span2Cap64p15_3_4)
        (.split 2 true
          (.split 0 false
            (.leaf leaf_Hlawka330_advB2Span2Cap64p15_3_5)
            (.leaf leaf_Hlawka330_advB2Span2Cap64p15_3_6))
          (.leaf leaf_Hlawka330_advB2Span2Cap64p15_3_7))))
    (.split 1 true
      (.split 1 false
        (.leaf leaf_Hlawka330_advB2Span2Cap64p15_3_8)
        (.split 2 true
          (.split 0 false
            (.leaf leaf_Hlawka330_advB2Span2Cap64p15_3_9)
            (.leaf leaf_Hlawka330_advB2Span2Cap64p15_3_10))
          (.leaf leaf_Hlawka330_advB2Span2Cap64p15_3_11)))
      (.leaf leaf_Hlawka330_advB2Span2Cap64p15_3_12))

private theorem support_Hlawka330_advB2Span2Cap64p15_3 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p15_3.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p15_3_0_valid : leaf_Hlawka330_advB2Span2Cap64p15_3_0.Valid model_Hlawka330_advB2Span2Cap64p15_3 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p15_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p15_3_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p15_3_1_valid : leaf_Hlawka330_advB2Span2Cap64p15_3_1.Valid model_Hlawka330_advB2Span2Cap64p15_3 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p15_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p15_3_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p15_3_2_valid : leaf_Hlawka330_advB2Span2Cap64p15_3_2.Valid model_Hlawka330_advB2Span2Cap64p15_3 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p15_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p15_3_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p15_3_3_valid : leaf_Hlawka330_advB2Span2Cap64p15_3_3.Valid model_Hlawka330_advB2Span2Cap64p15_3 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p15_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p15_3_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p15_3_4_valid : leaf_Hlawka330_advB2Span2Cap64p15_3_4.Valid model_Hlawka330_advB2Span2Cap64p15_3 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p15_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p15_3_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p15_3_5_valid : leaf_Hlawka330_advB2Span2Cap64p15_3_5.Valid model_Hlawka330_advB2Span2Cap64p15_3 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p15_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 2 true false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p15_3_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p15_3_6_valid : leaf_Hlawka330_advB2Span2Cap64p15_3_6.Valid model_Hlawka330_advB2Span2Cap64p15_3 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p15_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 2 true false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p15_3_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p15_3_7_valid : leaf_Hlawka330_advB2Span2Cap64p15_3_7.Valid model_Hlawka330_advB2Span2Cap64p15_3 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p15_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p15_3_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p15_3_8_valid : leaf_Hlawka330_advB2Span2Cap64p15_3_8.Valid model_Hlawka330_advB2Span2Cap64p15_3 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p15_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p15_3_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p15_3_9_valid : leaf_Hlawka330_advB2Span2Cap64p15_3_9.Valid model_Hlawka330_advB2Span2Cap64p15_3 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p15_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p15_3_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p15_3_10_valid : leaf_Hlawka330_advB2Span2Cap64p15_3_10.Valid model_Hlawka330_advB2Span2Cap64p15_3 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p15_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p15_3_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p15_3_11_valid : leaf_Hlawka330_advB2Span2Cap64p15_3_11.Valid model_Hlawka330_advB2Span2Cap64p15_3 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p15_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p15_3_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p15_3_12_valid : leaf_Hlawka330_advB2Span2Cap64p15_3_12.Valid model_Hlawka330_advB2Span2Cap64p15_3 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p15_3) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p15_3_12 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p15_3 : tree_Hlawka330_advB2Span2Cap64p15_3.Valid model_Hlawka330_advB2Span2Cap64p15_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p15_3_0_valid,leaf_Hlawka330_advB2Span2Cap64p15_3_1_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p15_3_2_valid,leaf_Hlawka330_advB2Span2Cap64p15_3_3_valid⟩⟩,⟨leaf_Hlawka330_advB2Span2Cap64p15_3_4_valid,⟨⟨leaf_Hlawka330_advB2Span2Cap64p15_3_5_valid,leaf_Hlawka330_advB2Span2Cap64p15_3_6_valid⟩,leaf_Hlawka330_advB2Span2Cap64p15_3_7_valid⟩⟩⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p15_3_8_valid,⟨⟨leaf_Hlawka330_advB2Span2Cap64p15_3_9_valid,leaf_Hlawka330_advB2Span2Cap64p15_3_10_valid⟩,leaf_Hlawka330_advB2Span2Cap64p15_3_11_valid⟩⟩,leaf_Hlawka330_advB2Span2Cap64p15_3_12_valid⟩⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p15_3 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p15_3.orders model_Hlawka330_advB2Span2Cap64p15_3.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p15_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p15_3.orders model_Hlawka330_advB2Span2Cap64p15_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p15_3.orders model_Hlawka330_advB2Span2Cap64p15_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p15_3.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p15_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p15_0_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p15_0_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p15_0_5_valid
    · exact cap_Hlawka330_advB2Span2Cap64p15_0_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p15_0_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p15_0_6_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p15_3.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p15_3.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p15_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p15_3.signs i (model_Hlawka330_advB2Span2Cap64p15_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p15_3 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p15_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p15_3 valid_Hlawka330_advB2Span2Cap64p15_3
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (17/5 : ℝ)≤p) (hb : p≤(69/20 : ℝ))
    (i : Fin 4) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 4 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]]]
    let S : Fin 4 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![false,true,false]],![![true,true,true],![true,true,false],![false,false,false]],![![true,true,true],![true,true,false],![true,true,false]],![![true,true,true],![true,true,false],![false,true,false]]]
    OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p15_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p15_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p15_2 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p15_3 p ha hb X h

#print axioms solution
