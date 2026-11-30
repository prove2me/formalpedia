-- Prove2me | solution 1 for Hlawka350.advB2Span11p10
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:34:53.492133+00:00
-- url     : https://prove2.me/submissions/d9d15d42-50ac-42da-9878-f0a7fe3e9fc8

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLowerB2Span11N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10215844689665, 10215844689668), (10432946153773, 10432946153776), (10651292501080, 10651292501083),
  (10870872129182, 10870872129185), (11091673713336, 11091673713339), (11313686195878, 11313686195881), (11536898776187, 11536898776190),
  (11761300901166, 11761300901169), (11986882256197, 11986882256200), (12213632756554, 12213632756557), (12441542539229, 12441542539232),
  (12670601955163, 12670601955166), (12900801561840, 12900801561843), (13132132116235, 13132132116238), (13364584568090, 13364584568093),
  (13598150053498, 13598150053501), (13832819888778, 13832819888781), (14068585564628, 14068585564631), (14305438740529, 14305438740532),
  (14543371239404, 14543371239407), (14782375042504, 14782375042507), (15022442284503, 15022442284506), (15263565248820, 15263565248823),
  (15505736363116, 15505736363119), (15748948194989, 15748948194992), (15993193447842, 15993193447845), (16238464956915, 16238464956918),
  (16484755685478, 16484755685481), (16732058721175, 16732058721178), (16980367272505, 16980367272508), (17229674665448, 17229674665451),
  (17479974340211, 17479974340214), (17731259848104, 17731259848107), (17983524848528, 17983524848531), (18236763106078, 18236763106081),
  (18490968487748, 18490968487751), (18746134960243, 18746134960246), (19002256587386, 19002256587389), (19259327527610, 19259327527613),
  (19517342031552, 19517342031555), (19776294439718, 19776294439721), (20036179180235, 20036179180238), (20296990766683, 20296990766686),
  (20558723795991, 20558723795994), (20821372946413, 20821372946416), (21084932975566, 21084932975569), (21349398718535, 21349398718538),
  (21614765086042, 21614765086045), (21881027062666, 21881027062669), (22148179705132, 22148179705135), (22416218140642, 22416218140645),
  (22685137565273, 22685137565276), (22954933242409, 22954933242412), (23225600501235, 23225600501238), (23497134735272, 23497134735275),
  (23769531400952, 23769531400955), (24042786016248, 24042786016251), (24316894159331, 24316894159334), (24591851467279, 24591851467282),
  (24867653634816, 24867653634819), (25144296413093, 25144296413096), (25421775608499, 25421775608502), (25700087081514, 25700087081517),
  (25979226745585, 25979226745588)
]

def supportGridAdverse375BLowerB2Span11N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLowerB2Span11N64[i.val]!⟩

theorem supportGridValidAdverse375BLowerB2Span11N64 : supportGridAdverse375BLowerB2Span11N64.Valid (73/53:ℚ) (73/53:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (18/5 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (265407583517/1250000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (722648454239/5000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (1515407583517/1250000000000 : ℝ) ^ (18/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1515407583517/1250000000000:ℚ)) (y:=(2:ℚ)) (p:=(18/5:ℚ)) ⟨1515407583517, 1250000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6784278788307/5000000000000 : ℝ) ^ (18/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6784278788307/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(18/5:ℚ)) ⟨6784278788307, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (18/5 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(32779/25000:ℚ),(50721/25000:ℚ),(368499/500000:ℚ),(265407583517/1250000000000:ℚ),(722648454239/5000000000000:ℚ)⟩
private def cap_adv350B2Span11_12_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(376919/50000000:ℚ),(376919/50000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_12_0_valid : cap_adv350B2Span11_12_0.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_12_0) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_12_1 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2453781729917/2500000000000:ℚ),(8148761/100000000:ℚ),(750169/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_12_1_valid : cap_adv350B2Span11_12_1.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_12_1) (p:=(18/5:ℚ)) (caps:=![⟨(34005881379/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_12_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(981512693377/1000000000000:ℚ),(4430399/100000000:ℚ),(8148761/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_12_2_valid : cap_adv350B2Span11_12_2.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_12_2) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_12_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000004917/2500000000000:ℚ),(4451299/100000000:ℚ),(4451299/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_12_3_valid : cap_adv350B2Span11_12_3.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_12_3) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_12_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2500000004917/2500000000000:ℚ),(4451299/100000000:ℚ),(376919/50000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_12_4_valid : cap_adv350B2Span11_12_4.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_12_4) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_12_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8321869276509/10000000000000:ℚ),(19006957/50000000:ℚ),(1053171/25000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_12_5_valid : cap_adv350B2Span11_12_5.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_12_5) (p:=(18/5:ℚ)) (caps:=![⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_12_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8321869283953/10000000000000:ℚ),(10187681/50000000:ℚ),(19006957/50000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_12_6_valid : cap_adv350B2Span11_12_6.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_12_6) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_12_7 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000004917/2500000000000:ℚ),(21232607/100000000:ℚ),(4451299/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_12_7_valid : cap_adv350B2Span11_12_7.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_12_7) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_12_8 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(21232607/100000000:ℚ),(21232607/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_12_8_valid : cap_adv350B2Span11_12_8.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_12_8) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B2Span11_12 : ChartReplay 64 94 9 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB2Span11N64 (by decide) (73/53:ℚ) 1292699112670057371463240037322477602757072020676832720856713120113739979741354804808380315718561784568740318625101658424475781236533039006496333751752212410459581219737294852590648509257946507940334373586383920005075654848943685489929382866920129277613303540757609951192524026498072114166912416563555262784342150402207973751134028637205228069757808172549771368249720222840314454902000828026026243740905092374123006113252512949972874295844115221489329094178111178418082850194603890128506201676269071102917105953276999461161123766384616241286378644284644358509871568957601493180186775768181759607351317115759726598604718483468445695798349361741165534642631764534581850303483111253605235715003124585011116448874843270483807584394707300944119819748044864117220812160231080454067017929612272375469006039742576303868806539733232051352169416289910480048303300143810040849293223484243538698552551067123583623518279068992049607145919873981752129864692376802640505631665681753539031716304196384974487623022401262571597507943438467656008439825200694338819528694058670482166062300638622066295175176966399034627618363549619309865852717919191110763356953919358583758479565163541052767607088736435272091335752853872421741912173877811745939580273347769269564778660327916701576646758923776261803020394262736436197514638164916430076493970194976185842994676103173894372258907117171974942756275975703788492147894232217309953885029099999211333281077883352993538611308628720819999413994588522132419764385292699451776098636028205943861021818883763618002064967702142252272980458060642164383349466296584835181396843271468564791244345537522526387790138827477390614622480755167692233288172180593847104781468772835123102815360471396606283162966350847848421657438350971470489264750875912458285720727710936838742008168137191037264812856688035011719513894750187557555985043893044759827534960859146790123680788724979765946853886392867167684953943289033048400802977043113535272312427323375048980115464099688156694224139072481212621084049241417184420179121630062850456403085554063653230005955391177778936491212917723949686307637271345709569516235859854840458121205675364563966811713644390217082827363741076836912505725775064209032524063012090974993939077630292251597867586558099253610347337054133335028068534715888039036592001921448944817989210444998980836580494557634041112540710825441397703460318623740330421493050538688383667980387472263974701929919894791328050104 j.val
  caps := ![cap_adv350B2Span11_12_0,cap_adv350B2Span11_12_1,cap_adv350B2Span11_12_2,cap_adv350B2Span11_12_3,cap_adv350B2Span11_12_4,cap_adv350B2Span11_12_5,cap_adv350B2Span11_12_6,cap_adv350B2Span11_12_7,cap_adv350B2Span11_12_8]
  extra := asRow 0 0

private def leaf_adv350B2Span11_12_0 : ReplayLeaf 94 9 := (decodeReplayLeaf 16 4222729974418933187029591364241744376985517256150625986131986843498885557644098442411737344118057632590307151589572513024750571052527281948654992779250684192911808791691113721667863309378090425198646094751289501459931592269167495326363009253417090 (-1215900437093068977/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_12_1 : ReplayLeaf 94 9 := (decodeReplayLeaf 16 4184845650418525695832711561682543436892198113061669110452383031240162817168841564620367461027400047266762049252734685670293924462636145629931061599056988607769899832729693189809488332858602159972474178112309130341933566109376490852235993497886850 (-1204991952087285849/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_12_2 : ReplayLeaf 94 9 := (decodeReplayLeaf 16 4097725332972087551723718947633264609219268382775144824832576173065607387896959229505217997118200550926525595043394372370103979181716380277926322384923614445073418824032914488684148324609162674153848323114844764818993989394065339150614041825607810 (-294976594795683237/62500000000000000:ℚ) true)
private def leaf_adv350B2Span11_12_3 : ReplayLeaf 94 9 := (decodeReplayLeaf 16 4213396968202067853034232601989391623454997402854698580661174283824837501855527382530595735008893394413480899292793941591390697030915938729611339848620132150999978143796228665771268946246608626798351109455650653120692894273102511924981495373099136 (-303303269471850747/62500000000000000:ℚ) true)
private def leaf_adv350B2Span11_12_4 : ReplayLeaf 94 9 := (decodeReplayLeaf 16 4215665942441375097118071374962980914187672891341543710802588711609615841184933312034148376991978184928670692025230260723705266987028846393268363385466257973140815836836603369211543073620234706900150528498924218849470511124675602855409421023731842 (-48554656718234073/10000000000000000:ℚ) true)
private def leaf_adv350B2Span11_12_5 : ReplayLeaf 94 9 := (decodeReplayLeaf 16 4208853315445482358570945364986637403140769310015262392761326850684642802453186859984056639765234479801817894348635160296339617650105793973055659847404268923872058756132055946192025864575702077578414756332218102646760665715678410029392466029961344 (-1211904776492062443/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_12_6 : ReplayLeaf 94 9 := (decodeReplayLeaf 16 4096584451330780133481130490129419805933452644527766185788257439119322801903983593970402018624980039544509230581008433092532036769950313598143198871416526377964277255807529098497975423375719958995442595824155186650396896402990861760265713932722306 (-589788931757255931/125000000000000000:ℚ) true)
private def leaf_adv350B2Span11_12_7 : ReplayLeaf 94 9 := (decodeReplayLeaf 16 4185897659929969236528556073719212866125804638095388048907187382191338003687219648868061174642959019264937682759991785854117786371959380661465147531274240628977870476912172839486561259080997338228620623353526493146454962734817018112153267060584578 (-1205294873368332711/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_12_8 : ReplayLeaf 94 9 := (decodeReplayLeaf 16 4093276464998787669300671664391225226109916196541715280241000600911572005298113957634037106507714893975497461388407474998839388073549763040376372498269582143813354047730093413324006819783083324945680554118147736124276984400746495264955780545278082 (-1178625364216229223/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_12_9 : ReplayLeaf 94 9 := (decodeReplayLeaf 16 3990903793851214742638422282784580635468871581714177979792386634711638813084257001715183846761042740149589298959847965970111585398567168024939490423010338511032947170753556084423543189132344399814669759634040335859014435064522865368454576373932162 (-1436434995421587/312500000000000:ℚ) true)
private def leaf_adv350B2Span11_12_10 : ReplayLeaf 94 9 := (decodeReplayLeaf 16 4221902150845863376239704811218715512666317741836411799653108341503437027053749540702086785279216787786234400307065596301150546086043741049973978933642825678654412560022767642428079753918574309050296147808310156628293814319430442181480304314126466 (-7597887949780407/1562500000000000:ℚ) true)
private def leaf_adv350B2Span11_12_11 : ReplayLeaf 94 9 := (decodeReplayLeaf 16 4200169685274813038182134214413235572594157104845994429173670107883652132248924943245872059679547649094801279253699467345548154183752715887049823998096819748790263972310449810600263069417786765085379376984690998609723758274837968165464769138626688 (-37793886892454967/7812500000000000:ℚ) true)
private def leaf_adv350B2Span11_12_12 : ReplayLeaf 94 9 := (decodeReplayLeaf 16 4012035070199118952655046934772975449764676456112734466098460463402073256696908421647998472511521346918329458069358641275560431776597902834680807608861344432718943651560111972667752000718830013697893394210205166858489314110946729813171966942638210 (-304135322994356199/62500000000000000:ℚ) true)
private def leaf_adv350B2Span11_12_13 : ReplayLeaf 94 9 := (decodeReplayLeaf 16 4214337783363457161833992566948282093314270945858669877169165298096201151522932216684444849915124697371327482801930661798822147598790070303439984745045998187338699609479589606420235074618893592601696734727410722205728365727708749232839474897133698 (-303370995449808033/62500000000000000:ℚ) true)
private def leaf_adv350B2Span11_12_14 : ReplayLeaf 94 9 := (decodeReplayLeaf 16 4220676356208263031082949537754864013387689840871264877254113608106815939519285866108805286591011792948674220601524713581176552963181158086604992063386378825230535722837990957601307764488607752837133168139165736515768256805503498755131663468970114 (-151913640379621941/31250000000000000:ℚ) true)

private def tree_adv350B2Span11_12 : ChartTree 94 9 :=
  .split 1 true
    (.split 0 true
      (.split 0 false
        (.split 1 false
          (.split 2 true
            (.split 2 false
              (.split 1 true
                (.split 0 true
                  (.split 1 false
                    (.split 0 false
                      (.split 2 true
                        (.split 2 false
                          (.leaf leaf_adv350B2Span11_12_0)
                          (.leaf leaf_adv350B2Span11_12_1))
                        (.leaf leaf_adv350B2Span11_12_2))
                      (.leaf leaf_adv350B2Span11_12_3))
                    (.split 0 false
                      (.leaf leaf_adv350B2Span11_12_4)
                      (.leaf leaf_adv350B2Span11_12_5)))
                  (.leaf leaf_adv350B2Span11_12_6))
                (.leaf leaf_adv350B2Span11_12_7))
              (.leaf leaf_adv350B2Span11_12_8))
            (.leaf leaf_adv350B2Span11_12_9))
          (.leaf leaf_adv350B2Span11_12_10))
        (.split 1 false
          (.leaf leaf_adv350B2Span11_12_11)
          (.leaf leaf_adv350B2Span11_12_12)))
      (.leaf leaf_adv350B2Span11_12_13))
    (.leaf leaf_adv350B2Span11_12_14)

private def supportIndex_adv350B2Span11_12 {n : ℕ} (start : ℕ) (h : start+n≤94)
    (j : Fin n) : Fin 94 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_adv350B2Span11_12_through64 : ∀ j : Fin 64, ((model_adv350B2Span11_12.support (supportIndex_adv350B2Span11_12 0 (by decide) j)).witness).Valid supportGridAdverse375BLowerB2Span11N64 (73/53:ℚ) := by
  decide +kernel

private theorem support_adv350B2Span11_12_through94 : ∀ j : Fin 30, ((model_adv350B2Span11_12.support (supportIndex_adv350B2Span11_12 64 (by decide) j)).witness).Valid supportGridAdverse375BLowerB2Span11N64 (73/53:ℚ) := by
  decide +kernel

private theorem support_adv350B2Span11_12 : ∀ j, ((model_adv350B2Span11_12.support j).witness).Valid supportGridAdverse375BLowerB2Span11N64 (73/53:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_adv350B2Span11_12 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_adv350B2Span11_12_through64 a
    rwa [hEq] at hValid
  by_cases ht94 : j.val<94
  · let a : Fin 30 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_adv350B2Span11_12 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_adv350B2Span11_12_through94 a
    rwa [hEq] at hValid
  omega

private theorem leaf_adv350B2Span11_12_0_valid : leaf_adv350B2Span11_12_0.Valid model_adv350B2Span11_12 (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_12) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false) leaf_adv350B2Span11_12_0 (by decide +kernel)
private theorem leaf_adv350B2Span11_12_1_valid : leaf_adv350B2Span11_12_1.Valid model_adv350B2Span11_12 (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_12) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false true) leaf_adv350B2Span11_12_1 (by decide +kernel)
private theorem leaf_adv350B2Span11_12_2_valid : leaf_adv350B2Span11_12_2.Valid model_adv350B2Span11_12 ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_12) (R:=(((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true true) leaf_adv350B2Span11_12_2 (by decide +kernel)
private theorem leaf_adv350B2Span11_12_3_valid : leaf_adv350B2Span11_12_3.Valid model_adv350B2Span11_12 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_12) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_adv350B2Span11_12_3 (by decide +kernel)
private theorem leaf_adv350B2Span11_12_4_valid : leaf_adv350B2Span11_12_4.Valid model_adv350B2Span11_12 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_12) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_adv350B2Span11_12_4 (by decide +kernel)
private theorem leaf_adv350B2Span11_12_5_valid : leaf_adv350B2Span11_12_5.Valid model_adv350B2Span11_12 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_12) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_adv350B2Span11_12_5 (by decide +kernel)
private theorem leaf_adv350B2Span11_12_6_valid : leaf_adv350B2Span11_12_6.Valid model_adv350B2Span11_12 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_12) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true true) leaf_adv350B2Span11_12_6 (by decide +kernel)
private theorem leaf_adv350B2Span11_12_7_valid : leaf_adv350B2Span11_12_7.Valid model_adv350B2Span11_12 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_12) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true true) leaf_adv350B2Span11_12_7 (by decide +kernel)
private theorem leaf_adv350B2Span11_12_8_valid : leaf_adv350B2Span11_12_8.Valid model_adv350B2Span11_12 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_12) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false true) leaf_adv350B2Span11_12_8 (by decide +kernel)
private theorem leaf_adv350B2Span11_12_9_valid : leaf_adv350B2Span11_12_9.Valid model_adv350B2Span11_12 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_12) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true true) leaf_adv350B2Span11_12_9 (by decide +kernel)
private theorem leaf_adv350B2Span11_12_10_valid : leaf_adv350B2Span11_12_10.Valid model_adv350B2Span11_12 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_12) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true) leaf_adv350B2Span11_12_10 (by decide +kernel)
private theorem leaf_adv350B2Span11_12_11_valid : leaf_adv350B2Span11_12_11.Valid model_adv350B2Span11_12 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_12) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false) leaf_adv350B2Span11_12_11 (by decide +kernel)
private theorem leaf_adv350B2Span11_12_12_valid : leaf_adv350B2Span11_12_12.Valid model_adv350B2Span11_12 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_12) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) leaf_adv350B2Span11_12_12 (by decide +kernel)
private theorem leaf_adv350B2Span11_12_13_valid : leaf_adv350B2Span11_12_13.Valid model_adv350B2Span11_12 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_12) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) leaf_adv350B2Span11_12_13 (by decide +kernel)
private theorem leaf_adv350B2Span11_12_14_valid : leaf_adv350B2Span11_12_14.Valid model_adv350B2Span11_12 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_12) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B2Span11_12_14 (by decide +kernel)

private theorem valid_adv350B2Span11_12 : tree_adv350B2Span11_12.Valid model_adv350B2Span11_12 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv350B2Span11_12_0_valid,leaf_adv350B2Span11_12_1_valid⟩,leaf_adv350B2Span11_12_2_valid⟩,leaf_adv350B2Span11_12_3_valid⟩,⟨leaf_adv350B2Span11_12_4_valid,leaf_adv350B2Span11_12_5_valid⟩⟩,leaf_adv350B2Span11_12_6_valid⟩,leaf_adv350B2Span11_12_7_valid⟩,leaf_adv350B2Span11_12_8_valid⟩,leaf_adv350B2Span11_12_9_valid⟩,leaf_adv350B2Span11_12_10_valid⟩,⟨leaf_adv350B2Span11_12_11_valid,leaf_adv350B2Span11_12_12_valid⟩⟩,leaf_adv350B2Span11_12_13_valid⟩,leaf_adv350B2Span11_12_14_valid⟩

theorem middlePrimal_replay_adv350B2Span11_12 (p : ℝ) (hpa : (18/5 : ℝ)≤p) (hpb : p≤(73/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B2Span11_12.orders model_adv350B2Span11_12.signs := by
    simpa only [model_adv350B2Span11_12,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B2Span11_12.orders model_adv350B2Span11_12.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B2Span11_12.orders model_adv350B2Span11_12.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B2Span11_12.caps j).Valid (18/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B2Span11_12_0_valid
    · exact cap_adv350B2Span11_12_1_valid
    · exact cap_adv350B2Span11_12_2_valid
    · exact cap_adv350B2Span11_12_3_valid
    · exact cap_adv350B2Span11_12_4_valid
    · exact cap_adv350B2Span11_12_5_valid
    · exact cap_adv350B2Span11_12_6_valid
    · exact cap_adv350B2Span11_12_7_valid
    · exact cap_adv350B2Span11_12_8_valid
  have hExtra : model_adv350B2Span11_12.extra.eval (chartPoint p X)≤model_adv350B2Span11_12.extra.bound := by
    simp only [model_adv350B2Span11_12,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B2Span11_12.signs i (model_adv350B2Span11_12.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B2Span11_12 p (18/5 : ℝ) (73/20:ℚ) (73/53:ℚ) supportGridAdverse375BLowerB2Span11N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB2Span11N64,support_adv350B2Span11_12,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B2Span11_12 valid_adv350B2Span11_12
private def cap_adv350B2Span11_13_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8321869276509/10000000000000:ℚ),(1053171/25000000:ℚ),(19006957/50000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_13_5_valid : cap_adv350B2Span11_13_5.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_13_5) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_13_7 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2500000004917/2500000000000:ℚ),(4451299/100000000:ℚ),(21232607/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_13_7_valid : cap_adv350B2Span11_13_7.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_13_7) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_13_8 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8321869283953/10000000000000:ℚ),(19006957/50000000:ℚ),(10187681/50000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_13_8_valid : cap_adv350B2Span11_13_8.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_13_8) (p:=(18/5:ℚ)) (caps:=![⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_13_10 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6779395183953/10000000000000:ℚ),(913451/2500000:ℚ),(913451/2500000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_13_10_valid : cap_adv350B2Span11_13_10.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_13_10) (p:=(18/5:ℚ)) (caps:=![⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B2Span11_13 : ChartReplay 64 138 12 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB2Span11N64 (by decide) (73/53:ℚ) 156838876382360921151960997012406513844851504235445048677535109259650775663177056089256560282331340627149163710425023101019653428744056102444606735994140690988716521257722036270606814122976961687333881869525389418125344757360049674496544417292276839837772411544331814224019017570243729760525252883550409505330188328231515906982478880346122759308690203038265607100699173706349988057651903475280070712677657121673280618513701532486672301454063747684529083295891072493022268180986801088033416612525952587662131245322878656380006977352351940302895635821436426958703806085119080124321714455481541666774924375155983291618247027794705414672016463085787510794993398307793374331351053881581743477887635272106037996921753175950841452011545187680126963831153426663731727761988089548747367157813088896941402634206069628281425309666280524226015865090604855594077234994188219689030186031838559040234060294822481491473672156147389718747900189872146542965371616811234502022900996586491823606566639856870607059207015985334357330417684393583760362270196321764967517986552011440290808027575789436797137241329834816727701037151869388422058066868675129333783600071562455928060791778799845614838448797296650842898647881551989657860657714238180850130857332416080831599491019226507925698763464709200169881563138662118902313717705523721458125304737552517665309835393120239686035594719662915331586511160528007652745527579711259848187120791465885106333642046207326681185003611990957169421989461935383812846210564743057637261790219958299384327538059660737687777603608124668420031137881374079260090368055464675578363848298751989563096634802371429332193426200909147596263032764681648925227738957031470601341668602655875899087965786977316627340186704632223404915039532165613408616666087099457680325426392593620534156362380486825133028878874449856916652882867863675782381646941700025679110316854368610467724046057371244865295418977073150432573232751610192096144065033259224177508592396138740326293402901549000949335755085850967238708125837967339179863661256195422677464552785612378367715576508238339760539742754671236845267524005820066410636022973788699065904589089082802969092491394267371786408859028745427138400921517383266499315941117289715522635412651384776650824968169508394384157664748621178243628694411280621321550366872970544384859319449072984672282592115488778669493900668795074365878711423146658388475513767274067500954421927169700215202217155561060002315780023036561278214056003125103162974370776918286625480078097283716405190744288074612926563458889959200489044605647215930978091542566579805739808384755694670587528936696319445008661023821003814245734807829351940066567780716349160666407444293286099687578921404111852212326811970578029268333870295000820507677039178853890425684193879119658669260836832944550788038336421102711459781030694533350214888319666849793740503086514001739424393259215048113005685756219667124215929149043252867927491865180215431764524147305767172580290554509362641921335791573267524008698617163216434888314391423857245194740506465085689417272449700734078136838264350457789239459252090762652701671350966472762704324118315403797738219485668886112644414421722295184742906869142841848362496000335650459829701350930847210432992541054920066753760322783170334324676688251659999158139619898387198087078110774067421034177980469708250666521522728684357922660759778559360328514447404245948513111775088258281871956024053502015129899394276045285492064307203239523727930960188087770746527449857760814127778519957654237453401724392828907845631968618390484351315191861229260239405352839 j.val
  caps := ![cap_adv350B2Span11_12_0,cap_adv350B2Span11_12_3,cap_adv350B2Span11_12_1,cap_adv350B2Span11_12_4,cap_adv350B2Span11_12_2,cap_adv350B2Span11_13_5,cap_adv350B2Span11_12_5,cap_adv350B2Span11_13_7,cap_adv350B2Span11_13_8,cap_adv350B2Span11_12_7,cap_adv350B2Span11_13_10,cap_adv350B2Span11_12_6]
  extra := asRow 0 0

private def leaf_adv350B2Span11_13_0 : ReplayLeaf 138 12 := (decodeReplayLeaf 16 4224719334849892405202465846313058514881003575340966777751903020686036228220094347704980121522589642113969474996886889960557508269328650949284139182639513027387078493583600683493550658091643859030218821165571579287128749069983641150322065831452802 (-1216473270787711599/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_13_1 : ReplayLeaf 138 12 := (decodeReplayLeaf 16 4211968398203686320606524623653410186301885108203863917987841875087495610498991909839119045835961692730899698833408521797478818117396767082347310152750564835831601211540009026823268869053163069407793716083152237095931429380612623479580097862377600 (-1212801748069998633/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_13_2 : ReplayLeaf 138 12 := (decodeReplayLeaf 16 4221794629113132930551183405964685779076404180392843477830938670373471229709553154095449085677974876408918510792415022115218662238465536066216005343772707618884123587174667438003768999253321881657423442739968162715325436345540935136265840536322178 (-1215631117538610657/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_13_3 : ReplayLeaf 138 12 := (decodeReplayLeaf 16 4169435634641758104679334140486834364460386401046909619061629056941623964333060122299493207147905669047596768675622542424253580289795328780262379722172697753236093538179332890059290026770155820021288151198857078243435858197661533799103357252571266 (-1200554764805531139/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_13_4 : ReplayLeaf 138 12 := (decodeReplayLeaf 16 4205196196045292569720337543450437801038943242878351111784385699272407144511414085770087726535924142370964114077444228193234067637625823865456073429618629685619554599049077434048517799721163155334531667986145675999163632976507497990255535650422914 (-1210851732214313031/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_13_5 : ReplayLeaf 138 12 := (decodeReplayLeaf 16 4029727292056333569140340587779203761354438995459136719061886336297768760465102550500203388485372080524515292257314129586501521099689149250780376970002972157181911103285854109856861079546851278197284174421464546149736877207576105716728072798863617 (-1160326916686831359/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_13_6 : ReplayLeaf 138 12 := (decodeReplayLeaf 16 4173070509962550200895966832363624953242507804636330014354050721333871152416803111526828264826559624044204628452875338875574530646211383267935803604331396212420032614615102299661439810709313473054746954589021016357848463732160930692389022851793153 (-12016014153716703/2500000000000000:ℚ) true)
private def leaf_adv350B2Span11_13_7 : ReplayLeaf 138 12 := (decodeReplayLeaf 16 4148882391795004067657936651379151416062914455185707078236362258548898992438600098124236839251212144760997393516809783768697216021946278428573576627901542634226725374910514471229768629709131888614231424957739969058569390193982139247085556305101057 (-597318315623132277/125000000000000000:ℚ) true)
private def leaf_adv350B2Span11_13_8 : ReplayLeaf 138 12 := (decodeReplayLeaf 16 3777913373569019079111516695111603587856084803569362837917322010490507202832863353803823463893350510641253396832208698987590717512129547542754343548196315044975028310636987052844420005390588832950967405134334832476302464244694843907562407657078913 (-2354837965792943148663/500000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_13_9 : ReplayLeaf 138 12 := (decodeReplayLeaf 16 4224532213694869916749214901679322808843822501510210072234566781536244906496090984818280600058454110748692081941328795214127474235793264861314953502108330063786392730868631533526690504684108604640428744773367314460975213077130125735760063027347718 (-152052422933908629/31250000000000000:ℚ) true)
private def leaf_adv350B2Span11_13_10 : ReplayLeaf 138 12 := (decodeReplayLeaf 16 3253391886401451053946770181485880636738525482212697930626242612998146282248160430150397678525274650322141758379320212341039209405022361402804462739841715149865592731715811484277766882482250207099682845910242080117354010910600812894549820361801990 (-304178461975890958101/62500000000000000000:ℚ) true)
private def leaf_adv350B2Span11_13_11 : ReplayLeaf 138 12 := (decodeReplayLeaf 16 3985478660842919945762095448614046399052399740873400964280401161043752209101579564800959796896570748058489739021257671284145884767737998561901242817715535515713149644879927610203439355158691945869046754645397867487655678582650495126530814176526598 (-603900751205405157/125000000000000000:ℚ) true)
private def leaf_adv350B2Span11_13_12 : ReplayLeaf 138 12 := (decodeReplayLeaf 16 3623690222191372445166113957959683218956181115882722108310372804211178808550619944111223825538311727585429487818077546713505815735462474188902059934404220441448718899822831942952715004799720598311500068817814778256979255170789416085639634131747078 (-2387162656341610164321/500000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_13_13 : ReplayLeaf 138 12 := (decodeReplayLeaf 16 2330823199522325801406733722990782463157994006693313141602129168685162032697393873824590926683096984410958324553228918143989677449963871586714880361618275547695052567169365651177096187839652642388552592007005641241596947930127017933374859817910534 (-1213871394527047697391/250000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_13_14 : ReplayLeaf 138 12 := (decodeReplayLeaf 16 4198153001612838446806911899132125412312120080209210971191240651872685478057494450248463827450473444530138285285979351381214036703541316822695952093056615673621872694382763939549894115006827222431847048063394944682210375449518964849953698932658306 (-1208823714786487791/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_13_15 : ReplayLeaf 138 12 := (decodeReplayLeaf 16 3067174976648494181479321599895399842488973325807889055476611743347191629732055629691135850919967718283799271477235078828478450123413184409913961137792447726416926623016145158150472741911173933140920861939346257816391523226749480572670499417358602 (-12018739867210252299/2500000000000000000:ℚ) true)
private def leaf_adv350B2Span11_13_16 : ReplayLeaf 138 12 := (decodeReplayLeaf 16 2361319233296444793210678239101106823392909995311525082965729745743983147786760258115460799877292214715402272755000721426865262231257200877222725400328231548903203083545864390714361962907780435213804061311547765661861525638963392270032284036382986 (-2389310192666217726213/500000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_13_17 : ReplayLeaf 138 12 := (decodeReplayLeaf 16 3861963747589332091133146733731256351571360338048607688074651836569128325950040688981115016414573307280094693273767040046230389928661504622987798198771822208483735129401731551068869764920570587961182536448527501531513585463739198301862047153537153 (-2403119775218650485561/500000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_13_18 : ReplayLeaf 138 12 := (decodeReplayLeaf 16 2547550651190180144914381260330420149173176371865960864483023615286108628215652410914832229358762476337648592760051071248343850670814757465126958490837941663543291710103514444162745924416816623547621211532784848268435984859243096136495887440195850 (-1208929710376357327779/250000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_13_19 : ReplayLeaf 138 12 := (decodeReplayLeaf 16 1894023192977410669843950327780369234554787529353938185054104466787126391016170320957845042342150794227666255919076599405988669700720326637235228477284965816133001020405275153344005451698454772109798519472289937114852341932892160923376787536158986 (-238131879879892358049/50000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_13_20 : ReplayLeaf 138 12 := (decodeReplayLeaf 16 4174388588878024892944129721690197940300687185050119679474459384216915479005698780566971955102921847412065643414247458102900513113354698452996240759578447650829111642096555662607223766435213858159679065454083001902282095862162339628531775907750018 (-600990474023116509/125000000000000000:ℚ) true)
private def leaf_adv350B2Span11_13_21 : ReplayLeaf 138 12 := (decodeReplayLeaf 16 4088523759570957771815207913326748019652005245807014208357890301531596845185383089548070927276790577888509595082268032895341773250665187738288254120301920088005922510810151335097181230025632426531147328964709246185856915952264008782040410450690178 (-2354513791160145149667/500000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_13_22 : ReplayLeaf 138 12 := (decodeReplayLeaf 16 2746057388763150574234527549588663613979278511736265321450385848411840438680525502535035728667647236555550267061577963276500400010711250872288737601521133092495718525331675081092488858362738838200357626845240476807290009254657829051615356660834434 (-593519011413931216809/125000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_13_23 : ReplayLeaf 138 12 := (decodeReplayLeaf 16 2453779770754885002460249781671017695192515933361138400390456958770505460364618561498251080289248210866737738421524243039002473257703416942905437762836197383359647924749231849764910970257095855356503125766160282945119175546761628021174686151069826 (-150181462300145799591/31250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_13_24 : ReplayLeaf 138 12 := (decodeReplayLeaf 16 4141805154023238214169140668602030239645757635850738846982241585055996729797568452350514425025751482100113659771444388267415572894173556204715830079135965573306517246762226884241262121867015594062152330770645881974594023302178650846740863560589442 (-2418487114966177758183/500000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_13_25 : ReplayLeaf 138 12 := (decodeReplayLeaf 16 1688653844347232197075079271725644851765708806385229666723196936961935163712534272782027134470050976810844742616671444169557942826551655969974488402193428108389381341801036950462998794079275831018599350224434410546504882670502322865275185968251010 (-2373950571103439908587/500000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_13_26 : ReplayLeaf 138 12 := (decodeReplayLeaf 16 1527158676244971360416114044385511841888362230507372770838025029157374504857387932323296317480911673095752068268398056289868933853272784823768764566208313895853336766164194329181201035583821380300698736251894764832947596933614289220744624455954562 (-37222584079214939133/7812500000000000000:ℚ) true)
private def leaf_adv350B2Span11_13_27 : ReplayLeaf 138 12 := (decodeReplayLeaf 16 1733054980343866594076666461426165135358183707305905195609441996077625823666970306876931809190950616061755079933519121919058936686125929973066240410992062121397511426973571203592875200810085607458856525524112708543846024318134898018767503652020354 (-18960514181134001517/3906250000000000000:ℚ) true)

private def tree_adv350B2Span11_13 : ChartTree 138 12 :=
  .split 1 true
    (.split 0 true
      (.split 0 false
        (.split 2 false
          (.split 1 false
            (.split 2 true
              (.split 1 true
                (.split 0 true
                  (.split 1 false
                    (.split 0 false
                      (.leaf leaf_adv350B2Span11_13_0)
                      (.leaf leaf_adv350B2Span11_13_1))
                    (.leaf leaf_adv350B2Span11_13_2))
                  (.leaf leaf_adv350B2Span11_13_3))
                (.leaf leaf_adv350B2Span11_13_4))
              (.leaf leaf_adv350B2Span11_13_5))
            (.leaf leaf_adv350B2Span11_13_6))
          (.split 1 false
            (.leaf leaf_adv350B2Span11_13_7)
            (.leaf leaf_adv350B2Span11_13_8)))
        (.split 1 false
          (.split 2 false
            (.leaf leaf_adv350B2Span11_13_9)
            (.leaf leaf_adv350B2Span11_13_10))
          (.split 2 false
            (.split 2 true
              (.leaf leaf_adv350B2Span11_13_11)
              (.leaf leaf_adv350B2Span11_13_12))
            (.leaf leaf_adv350B2Span11_13_13))))
      (.split 2 false
        (.split 0 false
          (.leaf leaf_adv350B2Span11_13_14)
          (.split 1 false
            (.leaf leaf_adv350B2Span11_13_15)
            (.leaf leaf_adv350B2Span11_13_16)))
        (.split 0 false
          (.leaf leaf_adv350B2Span11_13_17)
          (.split 1 false
            (.leaf leaf_adv350B2Span11_13_18)
            (.leaf leaf_adv350B2Span11_13_19)))))
    (.split 0 true
      (.split 2 false
        (.split 0 false
          (.split 2 true
            (.leaf leaf_adv350B2Span11_13_20)
            (.leaf leaf_adv350B2Span11_13_21))
          (.split 1 false
            (.leaf leaf_adv350B2Span11_13_22)
            (.leaf leaf_adv350B2Span11_13_23)))
        (.split 0 false
          (.leaf leaf_adv350B2Span11_13_24)
          (.split 1 false
            (.leaf leaf_adv350B2Span11_13_25)
            (.leaf leaf_adv350B2Span11_13_26))))
      (.leaf leaf_adv350B2Span11_13_27))

private def supportIndex_adv350B2Span11_13 {n : ℕ} (start : ℕ) (h : start+n≤138)
    (j : Fin n) : Fin 138 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_adv350B2Span11_13_through64 : ∀ j : Fin 64, ((model_adv350B2Span11_13.support (supportIndex_adv350B2Span11_13 0 (by decide) j)).witness).Valid supportGridAdverse375BLowerB2Span11N64 (73/53:ℚ) := by
  decide +kernel

private theorem support_adv350B2Span11_13_through128 : ∀ j : Fin 64, ((model_adv350B2Span11_13.support (supportIndex_adv350B2Span11_13 64 (by decide) j)).witness).Valid supportGridAdverse375BLowerB2Span11N64 (73/53:ℚ) := by
  decide +kernel

private theorem support_adv350B2Span11_13_through138 : ∀ j : Fin 10, ((model_adv350B2Span11_13.support (supportIndex_adv350B2Span11_13 128 (by decide) j)).witness).Valid supportGridAdverse375BLowerB2Span11N64 (73/53:ℚ) := by
  decide +kernel

private theorem support_adv350B2Span11_13 : ∀ j, ((model_adv350B2Span11_13.support j).witness).Valid supportGridAdverse375BLowerB2Span11N64 (73/53:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_adv350B2Span11_13 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_adv350B2Span11_13_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_adv350B2Span11_13 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_adv350B2Span11_13_through128 a
    rwa [hEq] at hValid
  by_cases ht138 : j.val<138
  · let a : Fin 10 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_adv350B2Span11_13 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_adv350B2Span11_13_through138 a
    rwa [hEq] at hValid
  omega

private theorem leaf_adv350B2Span11_13_0_valid : leaf_adv350B2Span11_13_0.Valid model_adv350B2Span11_13 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_13) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_adv350B2Span11_13_0 (by decide +kernel)
private theorem leaf_adv350B2Span11_13_1_valid : leaf_adv350B2Span11_13_1.Valid model_adv350B2Span11_13 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_13) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_adv350B2Span11_13_1 (by decide +kernel)
private theorem leaf_adv350B2Span11_13_2_valid : leaf_adv350B2Span11_13_2.Valid model_adv350B2Span11_13 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_13) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 1 false true) leaf_adv350B2Span11_13_2 (by decide +kernel)
private theorem leaf_adv350B2Span11_13_3_valid : leaf_adv350B2Span11_13_3.Valid model_adv350B2Span11_13 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_13) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true) leaf_adv350B2Span11_13_3 (by decide +kernel)
private theorem leaf_adv350B2Span11_13_4_valid : leaf_adv350B2Span11_13_4.Valid model_adv350B2Span11_13 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_13) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true true) leaf_adv350B2Span11_13_4 (by decide +kernel)
private theorem leaf_adv350B2Span11_13_5_valid : leaf_adv350B2Span11_13_5.Valid model_adv350B2Span11_13 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_13) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_adv350B2Span11_13_5 (by decide +kernel)
private theorem leaf_adv350B2Span11_13_6_valid : leaf_adv350B2Span11_13_6.Valid model_adv350B2Span11_13 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_13) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) leaf_adv350B2Span11_13_6 (by decide +kernel)
private theorem leaf_adv350B2Span11_13_7_valid : leaf_adv350B2Span11_13_7.Valid model_adv350B2Span11_13 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_13) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) leaf_adv350B2Span11_13_7 (by decide +kernel)
private theorem leaf_adv350B2Span11_13_8_valid : leaf_adv350B2Span11_13_8.Valid model_adv350B2Span11_13 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_13) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) leaf_adv350B2Span11_13_8 (by decide +kernel)
private theorem leaf_adv350B2Span11_13_9_valid : leaf_adv350B2Span11_13_9.Valid model_adv350B2Span11_13 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_13) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) leaf_adv350B2Span11_13_9 (by decide +kernel)
private theorem leaf_adv350B2Span11_13_10_valid : leaf_adv350B2Span11_13_10.Valid model_adv350B2Span11_13 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_13) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_adv350B2Span11_13_10 (by decide +kernel)
private theorem leaf_adv350B2Span11_13_11_valid : leaf_adv350B2Span11_13_11.Valid model_adv350B2Span11_13 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_13) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 2 true false) leaf_adv350B2Span11_13_11 (by decide +kernel)
private theorem leaf_adv350B2Span11_13_12_valid : leaf_adv350B2Span11_13_12.Valid model_adv350B2Span11_13 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_13) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 2 true true) leaf_adv350B2Span11_13_12 (by decide +kernel)
private theorem leaf_adv350B2Span11_13_13_valid : leaf_adv350B2Span11_13_13.Valid model_adv350B2Span11_13 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_13) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true) leaf_adv350B2Span11_13_13 (by decide +kernel)
private theorem leaf_adv350B2Span11_13_14_valid : leaf_adv350B2Span11_13_14.Valid model_adv350B2Span11_13 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_13) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 0 false false) leaf_adv350B2Span11_13_14 (by decide +kernel)
private theorem leaf_adv350B2Span11_13_15_valid : leaf_adv350B2Span11_13_15.Valid model_adv350B2Span11_13 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_13) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 0 false true).bisect 1 false false) leaf_adv350B2Span11_13_15 (by decide +kernel)
private theorem leaf_adv350B2Span11_13_16_valid : leaf_adv350B2Span11_13_16.Valid model_adv350B2Span11_13 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_13) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 0 false true).bisect 1 false true) leaf_adv350B2Span11_13_16 (by decide +kernel)
private theorem leaf_adv350B2Span11_13_17_valid : leaf_adv350B2Span11_13_17.Valid model_adv350B2Span11_13 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_13) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 0 false false) leaf_adv350B2Span11_13_17 (by decide +kernel)
private theorem leaf_adv350B2Span11_13_18_valid : leaf_adv350B2Span11_13_18.Valid model_adv350B2Span11_13 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_13) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 0 false true).bisect 1 false false) leaf_adv350B2Span11_13_18 (by decide +kernel)
private theorem leaf_adv350B2Span11_13_19_valid : leaf_adv350B2Span11_13_19.Valid model_adv350B2Span11_13 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_13) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 0 false true).bisect 1 false true) leaf_adv350B2Span11_13_19 (by decide +kernel)
private theorem leaf_adv350B2Span11_13_20_valid : leaf_adv350B2Span11_13_20.Valid model_adv350B2Span11_13 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_13) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 2 true false) leaf_adv350B2Span11_13_20 (by decide +kernel)
private theorem leaf_adv350B2Span11_13_21_valid : leaf_adv350B2Span11_13_21.Valid model_adv350B2Span11_13 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_13) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 2 true true) leaf_adv350B2Span11_13_21 (by decide +kernel)
private theorem leaf_adv350B2Span11_13_22_valid : leaf_adv350B2Span11_13_22.Valid model_adv350B2Span11_13 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 2 false false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_13) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 2 false false).bisect 0 false true).bisect 1 false false) leaf_adv350B2Span11_13_22 (by decide +kernel)
private theorem leaf_adv350B2Span11_13_23_valid : leaf_adv350B2Span11_13_23.Valid model_adv350B2Span11_13 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 2 false false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_13) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 2 false false).bisect 0 false true).bisect 1 false true) leaf_adv350B2Span11_13_23 (by decide +kernel)
private theorem leaf_adv350B2Span11_13_24_valid : leaf_adv350B2Span11_13_24.Valid model_adv350B2Span11_13 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_13) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 2 false true).bisect 0 false false) leaf_adv350B2Span11_13_24 (by decide +kernel)
private theorem leaf_adv350B2Span11_13_25_valid : leaf_adv350B2Span11_13_25.Valid model_adv350B2Span11_13 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 2 false true).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_13) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 2 false true).bisect 0 false true).bisect 1 false false) leaf_adv350B2Span11_13_25 (by decide +kernel)
private theorem leaf_adv350B2Span11_13_26_valid : leaf_adv350B2Span11_13_26.Valid model_adv350B2Span11_13 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 2 false true).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_13) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 2 false true).bisect 0 false true).bisect 1 false true) leaf_adv350B2Span11_13_26 (by decide +kernel)
private theorem leaf_adv350B2Span11_13_27_valid : leaf_adv350B2Span11_13_27.Valid model_adv350B2Span11_13 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_13) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true) leaf_adv350B2Span11_13_27 (by decide +kernel)

private theorem valid_adv350B2Span11_13 : tree_adv350B2Span11_13.Valid model_adv350B2Span11_13 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv350B2Span11_13_0_valid,leaf_adv350B2Span11_13_1_valid⟩,leaf_adv350B2Span11_13_2_valid⟩,leaf_adv350B2Span11_13_3_valid⟩,leaf_adv350B2Span11_13_4_valid⟩,leaf_adv350B2Span11_13_5_valid⟩,leaf_adv350B2Span11_13_6_valid⟩,⟨leaf_adv350B2Span11_13_7_valid,leaf_adv350B2Span11_13_8_valid⟩⟩,⟨⟨leaf_adv350B2Span11_13_9_valid,leaf_adv350B2Span11_13_10_valid⟩,⟨⟨leaf_adv350B2Span11_13_11_valid,leaf_adv350B2Span11_13_12_valid⟩,leaf_adv350B2Span11_13_13_valid⟩⟩⟩,⟨⟨leaf_adv350B2Span11_13_14_valid,⟨leaf_adv350B2Span11_13_15_valid,leaf_adv350B2Span11_13_16_valid⟩⟩,⟨leaf_adv350B2Span11_13_17_valid,⟨leaf_adv350B2Span11_13_18_valid,leaf_adv350B2Span11_13_19_valid⟩⟩⟩⟩,⟨⟨⟨⟨leaf_adv350B2Span11_13_20_valid,leaf_adv350B2Span11_13_21_valid⟩,⟨leaf_adv350B2Span11_13_22_valid,leaf_adv350B2Span11_13_23_valid⟩⟩,⟨leaf_adv350B2Span11_13_24_valid,⟨leaf_adv350B2Span11_13_25_valid,leaf_adv350B2Span11_13_26_valid⟩⟩⟩,leaf_adv350B2Span11_13_27_valid⟩⟩

theorem middlePrimal_replay_adv350B2Span11_13 (p : ℝ) (hpa : (18/5 : ℝ)≤p) (hpb : p≤(73/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B2Span11_13.orders model_adv350B2Span11_13.signs := by
    simpa only [model_adv350B2Span11_13,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B2Span11_13.orders model_adv350B2Span11_13.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B2Span11_13.orders model_adv350B2Span11_13.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B2Span11_13.caps j).Valid (18/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B2Span11_12_0_valid
    · exact cap_adv350B2Span11_12_3_valid
    · exact cap_adv350B2Span11_12_1_valid
    · exact cap_adv350B2Span11_12_4_valid
    · exact cap_adv350B2Span11_12_2_valid
    · exact cap_adv350B2Span11_13_5_valid
    · exact cap_adv350B2Span11_12_5_valid
    · exact cap_adv350B2Span11_13_7_valid
    · exact cap_adv350B2Span11_13_8_valid
    · exact cap_adv350B2Span11_12_7_valid
    · exact cap_adv350B2Span11_13_10_valid
    · exact cap_adv350B2Span11_12_6_valid
  have hExtra : model_adv350B2Span11_13.extra.eval (chartPoint p X)≤model_adv350B2Span11_13.extra.bound := by
    simp only [model_adv350B2Span11_13,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B2Span11_13.signs i (model_adv350B2Span11_13.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B2Span11_13 p (18/5 : ℝ) (73/20:ℚ) (73/53:ℚ) supportGridAdverse375BLowerB2Span11N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB2Span11N64,support_adv350B2Span11_13,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B2Span11_13 valid_adv350B2Span11_13
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (18/5 : ℝ)≤p) (hb : p≤(73/20 : ℝ))
    (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 2 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![true,false,false]],![![true,true,true],![true,true,false],![false,true,false]]]
    OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B2Span11_12 p ha hb X h
  · exact middlePrimal_replay_adv350B2Span11_13 p ha hb X h

#print axioms solution
