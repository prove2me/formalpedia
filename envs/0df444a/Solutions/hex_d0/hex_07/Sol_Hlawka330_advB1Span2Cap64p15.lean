-- Prove2me | solution 1 for Hlawka330.advB1Span2Cap64p15
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:15:48.950615+00:00
-- url     : https://prove2.me/submissions/0da6b401-403d-4de6-a6bf-a2bb5e974b04

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower330B1Span2N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10110856949009, 10110856949012), (10222072544842, 10222072544845), (10333645175571, 10333645175574),
  (10445573248784, 10445573248787), (10557855191201, 10557855191204), (10670489448300, 10670489448303), (10783474483958, 10783474483961),
  (10896808780095, 10896808780098), (11010490836334, 11010490836337), (11124519169663, 11124519169666), (11238892314114, 11238892314117),
  (11353608820441, 11353608820444), (11468667255814, 11468667255817), (11584066203516, 11584066203519), (11699804262653, 11699804262656),
  (11815880047862, 11815880047865), (11932292189037, 11932292189040), (12049039331054, 12049039331057), (12166120133507, 12166120133510),
  (12283533270446, 12283533270449), (12401277430131, 12401277430134), (12519351314776, 12519351314779), (12637753640317, 12637753640320),
  (12756483136172, 12756483136175), (12875538545011, 12875538545014), (12994918622537, 12994918622540), (13114622137260, 13114622137263),
  (13234647870290, 13234647870293), (13354994615122, 13354994615125), (13475661177439, 13475661177442), (13596646374905, 13596646374908),
  (13717949036974, 13717949036977), (13839568004700, 13839568004703), (13961502130549, 13961502130552), (14083750278217, 14083750278220),
  (14206311322453, 14206311322456), (14329184148882, 14329184148885), (14452367653838, 14452367653841), (14575860744194, 14575860744197),
  (14699662337201, 14699662337204), (14823771360327, 14823771360330), (14948186751101, 14948186751104), (15072907456961, 15072907456964),
  (15197932435100, 15197932435103), (15323260652325, 15323260652328), (15448891084911, 15448891084914), (15574822718457, 15574822718460),
  (15701054547753, 15701054547756), (15827585576642, 15827585576645), (15954414817891, 15954414817894), (16081541293056, 16081541293059),
  (16208964032359, 16208964032362), (16336682074564, 16336682074567), (16464694466851, 16464694466854), (16593000264700, 16593000264703),
  (16721598531773, 16721598531776), (16850488339798, 16850488339801), (16979668768456, 16979668768459), (17109138905273, 17109138905276),
  (17238897845507, 17238897845510), (17368944692047, 17368944692050), (17499278555305, 17499278555308), (17629898553113, 17629898553116),
  (17760803810627, 17760803810630), (17891993460222, 17891993460225), (18023466641400, 18023466641403), (18155222500695, 18155222500698),
  (18287260191577, 18287260191580), (18419578874362, 18419578874365), (18552177716121, 18552177716124), (18685055890595, 18685055890598),
  (18818212578104, 18818212578107), (18951646965465, 18951646965468), (19085358245907, 19085358245910), (19219345618989, 19219345618992),
  (19353608290521, 19353608290524), (19488145472482, 19488145472485), (19622956382945, 19622956382948), (19758040245997, 19758040246000),
  (19893396291668, 19893396291671), (20029023755855, 20029023755858), (20164921880248, 20164921880251), (20301089912260, 20301089912263),
  (20437527104961, 20437527104964), (20574232716999, 20574232717002), (20711206012543, 20711206012546), (20848446261210, 20848446261213),
  (20985952738001, 20985952738004), (21123724723236, 21123724723239), (21261761502492, 21261761502495), (21400062366541, 21400062366544),
  (21538626611285, 21538626611288), (21677453537699, 21677453537702), (21816542451773, 21816542451776), (21955892664449, 21955892664452),
  (22095503491567, 22095503491570), (22235374253808, 22235374253811), (22375504276636, 22375504276639), (22515892890248, 22515892890251),
  (22656539429515, 22656539429518), (22797443233931, 22797443233934), (22938603647563, 22938603647566), (23080020018997, 23080020019000),
  (23221691701286, 23221691701289), (23363618051905, 23363618051908), (23505798432697, 23505798432700), (23648232209829, 23648232209832),
  (23790918753741, 23790918753744), (23933857439101, 23933857439104), (24077047644757, 24077047644760), (24220488753694, 24220488753697),
  (24364180152990, 24364180152993), (24508121233767, 24508121233770), (24652311391153, 24652311391156), (24796750024236, 24796750024239),
  (24941436536023, 24941436536026), (25086370333397, 25086370333400), (25231550827080, 25231550827083), (25376977431589, 25376977431592),
  (25522649565195, 25522649565198), (25668566649889, 25668566649892), (25814728111340, 25814728111343), (25961133378857, 25961133378860),
  (26107781885352, 26107781885355), (26254673067302, 26254673067305), (26401806364716, 26401806364719), (26549181221096, 26549181221099),
  (26696797083399, 26696797083402)
]

def supportGridAdverse375BLower330B1Span2N128 : PowerGrid 128 := ⟨fun i => gridExponentsAdverse375BLower330B1Span2N128[i.val]!⟩

theorem supportGridValidAdverse375BLower330B1Span2N128 : supportGridAdverse375BLower330B1Span2N128.Valid (17/12:ℚ) (17/12:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (67/20 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2298713939301/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1582397958219/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12298713939301/10000000000000 : ℝ) ^ (67/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12298713939301/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(67/20:ℚ)) ⟨12298713939301, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (173513898719/125000000000 : ℝ) ^ (67/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(173513898719/125000000000:ℚ)) (y:=(3:ℚ)) (p:=(67/20:ℚ)) ⟨173513898719, 125000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (67/20 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(7609/6250:ℚ),(273273/125000:ℚ),(720403/1000000:ℚ),(2298713939301/10000000000000:ℚ),(1582397958219/10000000000000:ℚ)⟩
private def cap_Hlawka330_advB1Span2Cap64p15_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(354013/6250000:ℚ),(354013/6250000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p15_0_0_valid : cap_Hlawka330_advB1Span2Cap64p15_0_0.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p15_0_0) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p15_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(22987139/100000000:ℚ),(22987139/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p15_0_1_valid : cap_Hlawka330_advB1Span2Cap64p15_0_1.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p15_0_1) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p15_0_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(64591459901/78125000000:ℚ),(40310071/100000000:ℚ),(83119/1562500:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p15_0_2_valid : cap_Hlawka330_advB1Span2Cap64p15_0_2.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p15_0_2) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p15_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4133853441633/5000000000000:ℚ),(10962581/50000000:ℚ),(40310071/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p15_0_3_valid : cap_Hlawka330_advB1Span2Cap64p15_0_3.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p15_0_3) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p15_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(64591459901/78125000000:ℚ),(83119/1562500:ℚ),(40310071/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p15_0_4_valid : cap_Hlawka330_advB1Span2Cap64p15_0_4.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p15_0_4) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p15_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3348060216633/5000000000000:ℚ),(9632677/25000000:ℚ),(9632677/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p15_0_5_valid : cap_Hlawka330_advB1Span2Cap64p15_0_5.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p15_0_5) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB1Span2Cap64p15_0 : ChartReplay 128 38 6 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![true,true,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 283509275967471128778705609265805262966457778288612666281253672940534735808454106682423278522903171551983509951732474449837068110470574166822063303518491943346284050054274998377948786714193643394928511664980022037142084131335981800554243374887240356004832241141929842948339046883760138442341059889120182322814560324370505091436634300524225486080638101094030451119049496076993211856120640935171594926358128928608121553904930032647511953263309239495911009926267822873611702196287562571736257984206329316085402227258209597956820199067540939460734638710521700790979985341991267770441175283473407901134357348254592201383066609872744074535032446134446028930843547319865063641485042008355181180590289593929421819444555471743652190719080321631116421015450878000272775387159128424184385996819126976771676452798398768385631822195727693741944037914937395816702865491049112259084660383167169624285081750665862073322498812695704941616942260772051539346922168919435110933490754952857145502503149122 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p15_0_0,cap_Hlawka330_advB1Span2Cap64p15_0_1,cap_Hlawka330_advB1Span2Cap64p15_0_2,cap_Hlawka330_advB1Span2Cap64p15_0_3,cap_Hlawka330_advB1Span2Cap64p15_0_4,cap_Hlawka330_advB1Span2Cap64p15_0_5]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p15_0_0 : ReplayLeaf 38 6 := (decodeReplayLeaf 14 49676286857276972109148883694143990651314836501700615216479214904448295119472578386431992305617696325592503242831119358678233829540699203408836636016330760399270535507452590836309585413417603707779894033024427753728 (-212890794535266455763/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p15_0_1 : ReplayLeaf 38 6 := (decodeReplayLeaf 16 3425783345448047536939853292216002749026652320451707304629220527704695798106858796673172193141366164250577687718049056722806861602880249529912791691968151027253516556588067638773554178719147549328450415607734461701435031336267429297266734999798016 (-214244832100654731/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p15_0_2 : ReplayLeaf 38 6 := (decodeReplayLeaf 16 3261550176013147767641090981453447585913204051548582463950915476362975130979707398998966067313890557907163251228798783547019327575315544671453905593245817238279525088302474677406374157870904643789083570204812875993287277327969016160573479295910146 (-13229947701336081729/3125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p15_0_3 : ReplayLeaf 38 6 := (decodeReplayLeaf 11 2247646439516629750149077046924242186015359836038551937175962716694721939696982869718203957860340533283699959154342151032595060595543428822708360023066645582025016738050 (-2149103849929938487341/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p15_0_4 : ReplayLeaf 38 6 := (decodeReplayLeaf 16 1028586001665337079130732267936193204799938901806829569519910472658282629908294652667535543679377898236491463931179291575376493951715771421212188604667386609001229991675782605856099661178371679912534621604638246268997525145813721443366460759474432 (-1076095325423111064489/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p15_0_5 : ReplayLeaf 38 6 := (decodeReplayLeaf 16 3002369560205658463001918436659070516741097121819250524436312869434367340213969818751964406835190862280766357396869390523981294300667091876368858665195043019035624393862850207952058999998528930131338858434112337052466706751557240192587081611477250 (-1024816743266681379/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p15_0_6 : ReplayLeaf 38 6 := (decodeReplayLeaf 16 2590979898036291241101772754857479984929846584990088773155026652509577555854947268266782842731958818921362793069510118541253163984565228903352972130563840065977967552417285506218230232215755238044641262205231688684033399885758965417056337566105858 (-1061789282626761574857/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p15_0_7 : ReplayLeaf 38 6 := (decodeReplayLeaf 16 1015582123268515317822247671194132021952272360946117039732444774296060089811817127535257552002496871104516619282172137571136651814553515369899892318236434952117881478856693625203781576150712678594057985793495594910903037213323335550447082336239875 (-268996942283748013953/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p15_0_8 : ReplayLeaf 38 6 := (decodeReplayLeaf 16 2999696728295328642995766466585282549370356141908334018835596200287127661700953180065132666583516799666974683996760885563214819817796940382072873271185222418800916860947024596481979635650161211817372393401962123627711768231042453856127872643494017 (-2048671761158723638431/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p15_0_9 : ReplayLeaf 38 6 := (decodeReplayLeaf 16 2579167953266277801607403090835035841501151954396374641617438149795872188779198495893270952123083090018733991633906396124089721292397936050531323924800098058207319994648165187409610757217230362998954152168755679497971739193714504892611032786239749 (-1698578446633221/400000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p15_0_10 : ReplayLeaf 38 6 := (decodeReplayLeaf 14 87338334669300847643915566798476579459627833623760802201716932868946685837059046086291167952518984785514169528687230750555290589672857351645109851322490147382565724621122363312452560552627307423459341848085728329987 (-2152064117875080126873/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p15_0 : ChartTree 38 6 :=
  .split 0 true
    (.split 1 true
      (.split 0 false
        (.split 1 false
          (.leaf leaf_Hlawka330_advB1Span2Cap64p15_0_0)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p15_0_1))
        (.split 1 false
          (.leaf leaf_Hlawka330_advB1Span2Cap64p15_0_2)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p15_0_3)))
      (.split 0 false
        (.leaf leaf_Hlawka330_advB1Span2Cap64p15_0_4)
        (.split 1 false
          (.leaf leaf_Hlawka330_advB1Span2Cap64p15_0_5)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p15_0_6))))
    (.split 1 true
      (.split 1 false
        (.leaf leaf_Hlawka330_advB1Span2Cap64p15_0_7)
        (.split 0 false
          (.leaf leaf_Hlawka330_advB1Span2Cap64p15_0_8)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p15_0_9)))
      (.leaf leaf_Hlawka330_advB1Span2Cap64p15_0_10))

private theorem support_Hlawka330_advB1Span2Cap64p15_0 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p15_0.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p15_0_0_valid : leaf_Hlawka330_advB1Span2Cap64p15_0_0.Valid model_Hlawka330_advB1Span2Cap64p15_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p15_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p15_0_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p15_0_1_valid : leaf_Hlawka330_advB1Span2Cap64p15_0_1.Valid model_Hlawka330_advB1Span2Cap64p15_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p15_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p15_0_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p15_0_2_valid : leaf_Hlawka330_advB1Span2Cap64p15_0_2.Valid model_Hlawka330_advB1Span2Cap64p15_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p15_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p15_0_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p15_0_3_valid : leaf_Hlawka330_advB1Span2Cap64p15_0_3.Valid model_Hlawka330_advB1Span2Cap64p15_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p15_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p15_0_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p15_0_4_valid : leaf_Hlawka330_advB1Span2Cap64p15_0_4.Valid model_Hlawka330_advB1Span2Cap64p15_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p15_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p15_0_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p15_0_5_valid : leaf_Hlawka330_advB1Span2Cap64p15_0_5.Valid model_Hlawka330_advB1Span2Cap64p15_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p15_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p15_0_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p15_0_6_valid : leaf_Hlawka330_advB1Span2Cap64p15_0_6.Valid model_Hlawka330_advB1Span2Cap64p15_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p15_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p15_0_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p15_0_7_valid : leaf_Hlawka330_advB1Span2Cap64p15_0_7.Valid model_Hlawka330_advB1Span2Cap64p15_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p15_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p15_0_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p15_0_8_valid : leaf_Hlawka330_advB1Span2Cap64p15_0_8.Valid model_Hlawka330_advB1Span2Cap64p15_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p15_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p15_0_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p15_0_9_valid : leaf_Hlawka330_advB1Span2Cap64p15_0_9.Valid model_Hlawka330_advB1Span2Cap64p15_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p15_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p15_0_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p15_0_10_valid : leaf_Hlawka330_advB1Span2Cap64p15_0_10.Valid model_Hlawka330_advB1Span2Cap64p15_0 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p15_0) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p15_0_10 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p15_0 : tree_Hlawka330_advB1Span2Cap64p15_0.Valid model_Hlawka330_advB1Span2Cap64p15_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p15_0_0_valid,leaf_Hlawka330_advB1Span2Cap64p15_0_1_valid⟩,⟨leaf_Hlawka330_advB1Span2Cap64p15_0_2_valid,leaf_Hlawka330_advB1Span2Cap64p15_0_3_valid⟩⟩,⟨leaf_Hlawka330_advB1Span2Cap64p15_0_4_valid,⟨leaf_Hlawka330_advB1Span2Cap64p15_0_5_valid,leaf_Hlawka330_advB1Span2Cap64p15_0_6_valid⟩⟩⟩,⟨⟨leaf_Hlawka330_advB1Span2Cap64p15_0_7_valid,⟨leaf_Hlawka330_advB1Span2Cap64p15_0_8_valid,leaf_Hlawka330_advB1Span2Cap64p15_0_9_valid⟩⟩,leaf_Hlawka330_advB1Span2Cap64p15_0_10_valid⟩⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p15_0 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,true,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p15_0.orders model_Hlawka330_advB1Span2Cap64p15_0.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p15_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p15_0.orders model_Hlawka330_advB1Span2Cap64p15_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p15_0.orders model_Hlawka330_advB1Span2Cap64p15_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p15_0.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p15_0_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p15_0_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p15_0_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p15_0_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p15_0_4_valid
    · exact cap_Hlawka330_advB1Span2Cap64p15_0_5_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p15_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p15_0.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p15_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p15_0.signs i (model_Hlawka330_advB1Span2Cap64p15_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p15_0 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p15_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p15_0 valid_Hlawka330_advB1Span2Cap64p15_0

private def model_Hlawka330_advB1Span2Cap64p15_1 : ChartReplay 128 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![true,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 33642961786057364227165366336552270804843519859160695310778050943594015523879 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p15_1_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 12 778925429244421156169097786176673864771053138507070093702225125948034596202663387764089198354520549670125075391859960078881487156557366097753766000532754620693584024871479420756701184 (-259796288283979726413/62500000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p15_1 : ChartTree 3 0 :=
  .leaf leaf_Hlawka330_advB1Span2Cap64p15_1_0

private theorem support_Hlawka330_advB1Span2Cap64p15_1 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p15_1.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p15_1_0_valid : leaf_Hlawka330_advB1Span2Cap64p15_1_0.Valid model_Hlawka330_advB1Span2Cap64p15_1 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p15_1) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB1Span2Cap64p15_1_0 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p15_1 : tree_Hlawka330_advB1Span2Cap64p15_1.Valid model_Hlawka330_advB1Span2Cap64p15_1 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB1Span2Cap64p15_1_0_valid

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p15_1 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![true,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p15_1.orders model_Hlawka330_advB1Span2Cap64p15_1.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p15_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p15_1.orders model_Hlawka330_advB1Span2Cap64p15_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p15_1.orders model_Hlawka330_advB1Span2Cap64p15_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p15_1.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB1Span2Cap64p15_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p15_1.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p15_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p15_1.signs i (model_Hlawka330_advB1Span2Cap64p15_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p15_1 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p15_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p15_1 valid_Hlawka330_advB1Span2Cap64p15_1

private def model_Hlawka330_advB1Span2Cap64p15_2 : ChartReplay 128 7 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 9425437879200905696850116282639199338639428405310485542120137281458551233011651641108920042843640010434088898181868131976600066721749724631198185407521616442803330885428192038267899 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p15_2_0 : ReplayLeaf 7 0 := (decodeReplayLeaf 16 588075583698632188510036760311159326909717710422138932182586115786555251270457314903777552036167791472237642051661144669119442561241917819637618173045679011198270255226080761013610468864623000955761509942142816986578949961999812514483917262168064 (-1076066950347117573/250000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p15_2 : ChartTree 7 0 :=
  .leaf leaf_Hlawka330_advB1Span2Cap64p15_2_0

private theorem support_Hlawka330_advB1Span2Cap64p15_2 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p15_2.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p15_2_0_valid : leaf_Hlawka330_advB1Span2Cap64p15_2_0.Valid model_Hlawka330_advB1Span2Cap64p15_2 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p15_2) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB1Span2Cap64p15_2_0 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p15_2 : tree_Hlawka330_advB1Span2Cap64p15_2.Valid model_Hlawka330_advB1Span2Cap64p15_2 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB1Span2Cap64p15_2_0_valid

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p15_2 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p15_2.orders model_Hlawka330_advB1Span2Cap64p15_2.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p15_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p15_2.orders model_Hlawka330_advB1Span2Cap64p15_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p15_2.orders model_Hlawka330_advB1Span2Cap64p15_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p15_2.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB1Span2Cap64p15_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p15_2.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p15_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p15_2.signs i (model_Hlawka330_advB1Span2Cap64p15_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p15_2 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p15_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p15_2 valid_Hlawka330_advB1Span2Cap64p15_2
private def cap_Hlawka330_advB1Span2Cap64p15_3_0 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(22987139/100000000:ℚ),(354013/6250000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p15_3_0_valid : cap_Hlawka330_advB1Span2Cap64p15_3_0.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p15_3_0) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB1Span2Cap64p15_3 : ChartReplay 128 15 2 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 8390924901753848954301875033413834422312595899122948180365611555767326427440859143143084411489165686367011510442976739838847139667787679143578811904998462526185162065849077798532267929395461032019087575331781355308167305593976613278352563992354952074163339907036996089581893126022914779485638571118737962628183920856983936128878653393260504899763078258334361239456192672744592939679307917 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p15_3_0,cap_Hlawka330_advB1Span2Cap64p15_0_3]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p15_3_0 : ReplayLeaf 15 2 := (decodeReplayLeaf 16 1065283835847593516804243226745181917438676662170845098495962230757249103168814392561599592002441455589069722985955054198179924499830533382682241644810462083429142831060968151039070829073301117211828223368993705973296112020435956882291328777687169 (-537839139529693390401/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p15_3_1 : ReplayLeaf 15 2 := (decodeReplayLeaf 16 1493419773467304841830887143685588202379704188753620770656547766804175635721143545101614067184619347979150758464249227814376600898243813702320828930533730451539465087700027427195376185941917044141839233324524478422450084851484126634644588328387073 (-4063152972638301/976562500000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p15_3 : ChartTree 15 2 :=
  .split 1 true
    (.leaf leaf_Hlawka330_advB1Span2Cap64p15_3_0)
    (.leaf leaf_Hlawka330_advB1Span2Cap64p15_3_1)

private theorem support_Hlawka330_advB1Span2Cap64p15_3 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p15_3.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p15_3_0_valid : leaf_Hlawka330_advB1Span2Cap64p15_3_0.Valid model_Hlawka330_advB1Span2Cap64p15_3 ((tailRatioRanges (1:ℚ)).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p15_3) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true false) leaf_Hlawka330_advB1Span2Cap64p15_3_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p15_3_1_valid : leaf_Hlawka330_advB1Span2Cap64p15_3_1.Valid model_Hlawka330_advB1Span2Cap64p15_3 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p15_3) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p15_3_1 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p15_3 : tree_Hlawka330_advB1Span2Cap64p15_3.Valid model_Hlawka330_advB1Span2Cap64p15_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_Hlawka330_advB1Span2Cap64p15_3_0_valid,leaf_Hlawka330_advB1Span2Cap64p15_3_1_valid⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p15_3 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p15_3.orders model_Hlawka330_advB1Span2Cap64p15_3.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p15_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p15_3.orders model_Hlawka330_advB1Span2Cap64p15_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p15_3.orders model_Hlawka330_advB1Span2Cap64p15_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p15_3.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p15_3_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p15_0_3_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p15_3.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p15_3.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p15_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p15_3.signs i (model_Hlawka330_advB1Span2Cap64p15_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p15_3 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p15_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p15_3 valid_Hlawka330_advB1Span2Cap64p15_3

private def model_Hlawka330_advB1Span2Cap64p15_4 : ChartReplay 128 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 172522110467718770459249812659874720058016860192242585749109661893997504707928 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p15_4_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 1020970504056636530057517371206455980468262102296200820803564444193188687018373612390638794435013192852363730238302700466991369348809253487926793880897432427848980750738796335457877021205868119593244561079888958460638828836191323425887490161881088 (-414969038167590429411/100000000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p15_4 : ChartTree 3 0 :=
  .leaf leaf_Hlawka330_advB1Span2Cap64p15_4_0

private theorem support_Hlawka330_advB1Span2Cap64p15_4 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p15_4.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p15_4_0_valid : leaf_Hlawka330_advB1Span2Cap64p15_4_0.Valid model_Hlawka330_advB1Span2Cap64p15_4 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p15_4) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB1Span2Cap64p15_4_0 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p15_4 : tree_Hlawka330_advB1Span2Cap64p15_4.Valid model_Hlawka330_advB1Span2Cap64p15_4 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB1Span2Cap64p15_4_0_valid

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p15_4 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p15_4.orders model_Hlawka330_advB1Span2Cap64p15_4.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p15_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p15_4.orders model_Hlawka330_advB1Span2Cap64p15_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p15_4.orders model_Hlawka330_advB1Span2Cap64p15_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p15_4.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB1Span2Cap64p15_4.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p15_4.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p15_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p15_4.signs i (model_Hlawka330_advB1Span2Cap64p15_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p15_4 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p15_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p15_4 valid_Hlawka330_advB1Span2Cap64p15_4

private def model_Hlawka330_advB1Span2Cap64p15_5 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 2230048329782298326484854299059327172118575348658077 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p15_5_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 16 536692124948174204765563462892887808573078089819615765792364526334261845112138915301183231292123510561563741139250253859561294097799868183266576414988738465606141286879203050178042130195220975578983247217966407888272543274275206887059407677464576 (-532401513525096075381/125000000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p15_5 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB1Span2Cap64p15_5_0

private theorem support_Hlawka330_advB1Span2Cap64p15_5 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p15_5.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p15_5_0_valid : leaf_Hlawka330_advB1Span2Cap64p15_5_0.Valid model_Hlawka330_advB1Span2Cap64p15_5 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p15_5) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB1Span2Cap64p15_5_0 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p15_5 : tree_Hlawka330_advB1Span2Cap64p15_5.Valid model_Hlawka330_advB1Span2Cap64p15_5 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB1Span2Cap64p15_5_0_valid

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p15_5 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p15_5.orders model_Hlawka330_advB1Span2Cap64p15_5.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p15_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p15_5.orders model_Hlawka330_advB1Span2Cap64p15_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p15_5.orders model_Hlawka330_advB1Span2Cap64p15_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p15_5.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB1Span2Cap64p15_5.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p15_5.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p15_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p15_5.signs i (model_Hlawka330_advB1Span2Cap64p15_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p15_5 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p15_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p15_5 valid_Hlawka330_advB1Span2Cap64p15_5
private def cap_Hlawka330_advB1Span2Cap64p15_6_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4133853441633/5000000000000:ℚ),(40310071/100000000:ℚ),(10962581/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p15_6_4_valid : cap_Hlawka330_advB1Span2Cap64p15_6_4.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p15_6_4) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p15_6_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(354013/6250000:ℚ),(22987139/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p15_6_5_valid : cap_Hlawka330_advB1Span2Cap64p15_6_5.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p15_6_5) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB1Span2Cap64p15_6 : ChartReplay 128 58 8 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![true,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 12808908001917079368074023297825313197041450795313452431017039779641139117849802461089898409318097485428149775533805301351518683177409773292719419135889003533400815648310566233218367878037393773825883974558951462230561600161360033467526352029137695442152775584318307513520463238520019586865473838063431586554481935935053552861556855007116280120100305566022511617809243950161888190184702346225758335163908911514261378066530242984287535335178480543926810415465612704708612071587174256767901503044313288948896166649271027913705290095521810983887712981152085474617212422770568879505470266996289180277582126667475306572881909507334898382705447555348924232015454333879297584868434733838184293685056497146671891253223065412177215109638182162100527295872872236390816720616510896699323518835430084579659939875763586653925211362734533754791521232907860409543811062687147055899934971577014663925524011508248679382911216975591307492578816794454402253520866256313238368114490889742068524459448016702274160037559301423752830676425246581829146429119450561663636600793562367666965560207231682175771369299849375746263652064300720553435145700494839113506445580264786216791657481648024449056735256975351708577595690254540744407891214334666180681569720337700055561036802980795136160138403061521611614824611997377889896475321385152398746048972210104839756153708663846678265027088812879025476844080685031799490407936641215845740155905872823341924639910645753790993888486307571923600046290763099001735091379079453801478856100 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p15_0_0,cap_Hlawka330_advB1Span2Cap64p15_0_2,cap_Hlawka330_advB1Span2Cap64p15_0_4,cap_Hlawka330_advB1Span2Cap64p15_3_0,cap_Hlawka330_advB1Span2Cap64p15_6_4,cap_Hlawka330_advB1Span2Cap64p15_6_5,cap_Hlawka330_advB1Span2Cap64p15_0_1,cap_Hlawka330_advB1Span2Cap64p15_0_5]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p15_6_0 : ReplayLeaf 58 8 := (decodeReplayLeaf 16 342216097912153989544832262825604657769811542267277800938440527586718689488039722651518529235791761606556419544396481506611479987841424356578502530561105852316726906789020767013395147639909624570532359547975066018288186401092012807484184845615360 (-1057565832649538222601/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p15_6_1 : ReplayLeaf 58 8 := (decodeReplayLeaf 16 531141784340743169760995886605607106918354582155529443171611005878502208063595309398344011415504259498763257003445263594018562209208279706425395245092208812377909836297742249593342590148735641321435863133840953008169851241199698145202693639995648 (-6724889443032419913/1562500000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p15_6_2 : ReplayLeaf 58 8 := (decodeReplayLeaf 16 1218838805294588877760347913758388775082811741993330555874493360228389212456162202705910464127700470164978782670122810807249266160140754329691171186403107816725630773075103062544188056669204236243297611103538229977271858719407170316115240063889537 (-2137451119951752290019/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p15_6_3 : ReplayLeaf 58 8 := (decodeReplayLeaf 16 2728396553458246648264575173785320108661276640615961797169281541731883574780248108321352505786313688397053284147566392076532775693499721027319413213302821739584882510475931541214524028120921042985789925840253798700816240808215502455120270883819780 (-529279999509906452721/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p15_6_4 : ReplayLeaf 58 8 := (decodeReplayLeaf 16 1472543574718390145186681717891265792135837375543501367641091886834567740864770807770555676515871313059374517045684145901937059537705406998472544039794968427143118851644119561977946451623441498445300724114544410292724882570412018403099565355434244 (-531311919958859472681/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p15_6_5 : ReplayLeaf 58 8 := (decodeReplayLeaf 16 1819397301996962879879666511786652401914307598282441339669223913771120429615442453951469425046699738709776796177345762427972590142121233035106014969167521316340185872553819440690520342249056078588109848230734565812360746557069518718228708000370816 (-134364256214291091/31250000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p15_6_6 : ReplayLeaf 58 8 := (decodeReplayLeaf 16 1151253373818801430438605174694337388360678461677157509688836038887998694901748040825924679048476422716540087369060477605764365954911975776131806573802923035285335128532679900588966019507785020755639346386845538544155157816902943275713643024089221 (-2137679054083464289449/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p15_6_7 : ReplayLeaf 58 8 := (decodeReplayLeaf 16 2870447088207082605190760957408105635153904942776577096299086436853835235846100251483642878025325132415136297263710939163136456126552185937016558872020573598956115400818787901080836903702511728011246217380033649187179882809493287158690984313319554 (-1066007479958378475789/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p15_6_8 : ReplayLeaf 58 8 := (decodeReplayLeaf 16 2445531931793108600440833111635418818457354610889675079984467805882090775105148991922885825078040391082862113622547138079883859382930604881938752776590957343742510166091686874415663777808426044576510451823017626223637064957258902816595491265446407 (-1042202256077389401/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p15_6_9 : ReplayLeaf 58 8 := (decodeReplayLeaf 16 2055735332018053582714611878577736569660351206944019505124971325110478921791961260067792822619999661390072554509470102654742210657241904356184429882693690686135524393939091774230327445625377715090348442251685284596815365412295339680349158813622791 (-65920337033640398307/15625000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p15_6_10 : ReplayLeaf 58 8 := (decodeReplayLeaf 16 904680280253347858244214145748219926935688557095054302831451563265702314829620621385641384281533346150034111147291910408719724961620168859842859116359384195064791000132664504669735807004538648301769750528437667359842652305417572849402222836449799 (-524334770982261903/125000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p15_6 : ChartTree 58 8 :=
  .split 1 true
    (.split 0 false
      (.split 0 true
        (.split 1 false
          (.leaf leaf_Hlawka330_advB1Span2Cap64p15_6_0)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p15_6_1))
        (.leaf leaf_Hlawka330_advB1Span2Cap64p15_6_2))
      (.split 2 false
        (.split 1 false
          (.leaf leaf_Hlawka330_advB1Span2Cap64p15_6_3)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p15_6_4))
        (.leaf leaf_Hlawka330_advB1Span2Cap64p15_6_5)))
    (.split 1 false
      (.leaf leaf_Hlawka330_advB1Span2Cap64p15_6_6)
      (.split 2 false
        (.split 2 true
          (.leaf leaf_Hlawka330_advB1Span2Cap64p15_6_7)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p15_6_8))
        (.split 2 true
          (.leaf leaf_Hlawka330_advB1Span2Cap64p15_6_9)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p15_6_10))))

private theorem support_Hlawka330_advB1Span2Cap64p15_6 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p15_6.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p15_6_0_valid : leaf_Hlawka330_advB1Span2Cap64p15_6_0.Valid model_Hlawka330_advB1Span2Cap64p15_6 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p15_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p15_6_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p15_6_1_valid : leaf_Hlawka330_advB1Span2Cap64p15_6_1.Valid model_Hlawka330_advB1Span2Cap64p15_6 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p15_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p15_6_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p15_6_2_valid : leaf_Hlawka330_advB1Span2Cap64p15_6_2.Valid model_Hlawka330_advB1Span2Cap64p15_6 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p15_6) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p15_6_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p15_6_3_valid : leaf_Hlawka330_advB1Span2Cap64p15_6_3.Valid model_Hlawka330_advB1Span2Cap64p15_6 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p15_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p15_6_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p15_6_4_valid : leaf_Hlawka330_advB1Span2Cap64p15_6_4.Valid model_Hlawka330_advB1Span2Cap64p15_6 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p15_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p15_6_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p15_6_5_valid : leaf_Hlawka330_advB1Span2Cap64p15_6_5.Valid model_Hlawka330_advB1Span2Cap64p15_6 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p15_6) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false true) leaf_Hlawka330_advB1Span2Cap64p15_6_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p15_6_6_valid : leaf_Hlawka330_advB1Span2Cap64p15_6_6.Valid model_Hlawka330_advB1Span2Cap64p15_6 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p15_6) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p15_6_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p15_6_7_valid : leaf_Hlawka330_advB1Span2Cap64p15_6_7.Valid model_Hlawka330_advB1Span2Cap64p15_6 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p15_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true false) leaf_Hlawka330_advB1Span2Cap64p15_6_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p15_6_8_valid : leaf_Hlawka330_advB1Span2Cap64p15_6_8.Valid model_Hlawka330_advB1Span2Cap64p15_6 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p15_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p15_6_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p15_6_9_valid : leaf_Hlawka330_advB1Span2Cap64p15_6_9.Valid model_Hlawka330_advB1Span2Cap64p15_6 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p15_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false) leaf_Hlawka330_advB1Span2Cap64p15_6_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p15_6_10_valid : leaf_Hlawka330_advB1Span2Cap64p15_6_10.Valid model_Hlawka330_advB1Span2Cap64p15_6 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p15_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p15_6_10 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p15_6 : tree_Hlawka330_advB1Span2Cap64p15_6.Valid model_Hlawka330_advB1Span2Cap64p15_6 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p15_6_0_valid,leaf_Hlawka330_advB1Span2Cap64p15_6_1_valid⟩,leaf_Hlawka330_advB1Span2Cap64p15_6_2_valid⟩,⟨⟨leaf_Hlawka330_advB1Span2Cap64p15_6_3_valid,leaf_Hlawka330_advB1Span2Cap64p15_6_4_valid⟩,leaf_Hlawka330_advB1Span2Cap64p15_6_5_valid⟩⟩,⟨leaf_Hlawka330_advB1Span2Cap64p15_6_6_valid,⟨⟨leaf_Hlawka330_advB1Span2Cap64p15_6_7_valid,leaf_Hlawka330_advB1Span2Cap64p15_6_8_valid⟩,⟨leaf_Hlawka330_advB1Span2Cap64p15_6_9_valid,leaf_Hlawka330_advB1Span2Cap64p15_6_10_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p15_6 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p15_6.orders model_Hlawka330_advB1Span2Cap64p15_6.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p15_6,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p15_6.orders model_Hlawka330_advB1Span2Cap64p15_6.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p15_6.orders model_Hlawka330_advB1Span2Cap64p15_6.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p15_6.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p15_0_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p15_0_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p15_0_4_valid
    · exact cap_Hlawka330_advB1Span2Cap64p15_3_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p15_6_4_valid
    · exact cap_Hlawka330_advB1Span2Cap64p15_6_5_valid
    · exact cap_Hlawka330_advB1Span2Cap64p15_0_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p15_0_5_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p15_6.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p15_6.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p15_6,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p15_6.signs i (model_Hlawka330_advB1Span2Cap64p15_6.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p15_6 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p15_6,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p15_6 valid_Hlawka330_advB1Span2Cap64p15_6
private def model_Hlawka330_advB1Span2Cap64p15_7 : ChartReplay 128 28 4 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![true,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 38804784619739390943978995474657389708655005005067022023318916586646789966110780997357167897804023387750608170989128585923766589442417626206245482767821982959324911154852081730439370120312206202293706068935689266222524007328145548280672515274320534705557222044293809477219253456972655348257630787040206113999616924309290359970492459441213089156808501011320746188970947336539061313484197875208292668584148799645600747936921367694821520709484748518473441315420550926808199707298274480869596936231944231573371600627156972551273893726805990551556315360931029016792480852711686134875963014326648937641569981203172449453015616131640259818214215851907936810173045753902555210947292604556018280832851242282625029276154462071489413745 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p15_0_0,cap_Hlawka330_advB1Span2Cap64p15_0_1,cap_Hlawka330_advB1Span2Cap64p15_0_2,cap_Hlawka330_advB1Span2Cap64p15_0_3]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p15_7_0 : ReplayLeaf 28 4 := (decodeReplayLeaf 16 1140576502224397854517637823822827077518944968301643390438468765441059013786628568820534019422894114502160110504093086072900179276790656931812645008926722506493864091776382229006761949978531836069164499801835528524228437524608759366911323028324608 (-263224871681537967/62500000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p15_7_1 : ReplayLeaf 28 4 := (decodeReplayLeaf 16 455185181683102236623580867837500149782982352623513563412384321771385323201091827831644611158531661888260683189912915115379216480270294899927658713135295286443567841986764635303206856537831254975091134572254127638605848681270957604815845872382210 (-132571384423682435997/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p15_7_2 : ReplayLeaf 28 4 := (decodeReplayLeaf 16 365919039888914056535703570507633028281463198304409895498283269119633517840498657045460336425617032803480338837044674867254228727968802040760516033241283686160163699621599478589330640063009324327178443444131742049064187646708126852918504511205506 (-266643015742257328491/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p15_7_3 : ReplayLeaf 28 4 := (decodeReplayLeaf 16 328382859173311565687760764339685654258015368829164141827179242104375663494649665387964223693354170933687193392442814271398167016534245296334150017458080546908354955480832076464355702998596748781137347228905371887574487587905414335587563346592002 (-1055885665573049078979/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p15_7_4 : ReplayLeaf 28 4 := (decodeReplayLeaf 16 3281804321946883281038818144546019731317724944077872757845381812628125231497299669722344363265625241212822866593092235883474497360001841409842276118388127299893252609343412865059982350557255910346223257999189573846584759462116224753089755094257794 (-537982110871646825703/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p15_7_5 : ReplayLeaf 28 4 := (decodeReplayLeaf 16 3712391067433854543631844599691864664438483481122683468517944328716056637672846085605942105289991559897203105048852936047990005107721211284367158258342124336015336238137309345481929398340833740121954105029153419268818282640412524275500283252768898 (-1068952537546326141/250000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p15_7 : ChartTree 28 4 :=
  .split 0 true
    (.split 1 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_Hlawka330_advB1Span2Cap64p15_7_0)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p15_7_1))
        (.split 0 false
          (.leaf leaf_Hlawka330_advB1Span2Cap64p15_7_2)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p15_7_3)))
      (.leaf leaf_Hlawka330_advB1Span2Cap64p15_7_4))
    (.leaf leaf_Hlawka330_advB1Span2Cap64p15_7_5)

private theorem support_Hlawka330_advB1Span2Cap64p15_7 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p15_7.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p15_7_0_valid : leaf_Hlawka330_advB1Span2Cap64p15_7_0.Valid model_Hlawka330_advB1Span2Cap64p15_7 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p15_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p15_7_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p15_7_1_valid : leaf_Hlawka330_advB1Span2Cap64p15_7_1.Valid model_Hlawka330_advB1Span2Cap64p15_7 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p15_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p15_7_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p15_7_2_valid : leaf_Hlawka330_advB1Span2Cap64p15_7_2.Valid model_Hlawka330_advB1Span2Cap64p15_7 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p15_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p15_7_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p15_7_3_valid : leaf_Hlawka330_advB1Span2Cap64p15_7_3.Valid model_Hlawka330_advB1Span2Cap64p15_7 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p15_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p15_7_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p15_7_4_valid : leaf_Hlawka330_advB1Span2Cap64p15_7_4.Valid model_Hlawka330_advB1Span2Cap64p15_7 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p15_7) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p15_7_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p15_7_5_valid : leaf_Hlawka330_advB1Span2Cap64p15_7_5.Valid model_Hlawka330_advB1Span2Cap64p15_7 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p15_7) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p15_7_5 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p15_7 : tree_Hlawka330_advB1Span2Cap64p15_7.Valid model_Hlawka330_advB1Span2Cap64p15_7 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p15_7_0_valid,leaf_Hlawka330_advB1Span2Cap64p15_7_1_valid⟩,⟨leaf_Hlawka330_advB1Span2Cap64p15_7_2_valid,leaf_Hlawka330_advB1Span2Cap64p15_7_3_valid⟩⟩,leaf_Hlawka330_advB1Span2Cap64p15_7_4_valid⟩,leaf_Hlawka330_advB1Span2Cap64p15_7_5_valid⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p15_7 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p15_7.orders model_Hlawka330_advB1Span2Cap64p15_7.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p15_7,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p15_7.orders model_Hlawka330_advB1Span2Cap64p15_7.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p15_7.orders model_Hlawka330_advB1Span2Cap64p15_7.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p15_7.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p15_0_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p15_0_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p15_0_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p15_0_3_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p15_7.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p15_7.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p15_7,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p15_7.signs i (model_Hlawka330_advB1Span2Cap64p15_7.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p15_7 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p15_7,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p15_7 valid_Hlawka330_advB1Span2Cap64p15_7
private def model_Hlawka330_advB1Span2Cap64p15_8 : ChartReplay 128 39 6 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![true,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 16276572782515012485463335097935270265353642348872419497183234629255828554231815056907775083367387575884290334195737738368249425790468364621513885778813581016007289738814889911231304285146607332901980734139626010227147881249296356818289208803251181424385697636043641569933048817049017512876361671643785990599866676800264586162641955260821152656190505082276569712333552598554998816115052465861235934602436089537397703617725892888665668811266370795300587556626383802953782263637049404005259805147723723263794627325316483522608815637485894136275103783773137209201458300410850774084162281590444859512605725538049166632152478908032506827104873267854766799879596430667676837267294720846883631477971209783290010479904684083538229511274274377860545004301928642000377514941020570270521616583567690234901703131361122886140351457912020940459714693150339817036955067434454846799583151952165593481485631000998698894214475727363323285910995240798447111559398814332575582437695625734663220613218125174069629940440908723390197 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p15_0_0,cap_Hlawka330_advB1Span2Cap64p15_0_2,cap_Hlawka330_advB1Span2Cap64p15_0_4,cap_Hlawka330_advB1Span2Cap64p15_0_5,cap_Hlawka330_advB1Span2Cap64p15_0_1,cap_Hlawka330_advB1Span2Cap64p15_0_3]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p15_8_0 : ReplayLeaf 39 6 := (decodeReplayLeaf 16 567161773180806785940209729175548906818503312526468223593190067529336053731082242117692566597434701507782864602906931373505279564090602090072663282652631290867792165135063240083929812718627115110063076978178826357778534954396664289987770028916992 (-65948531746346006403/15625000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p15_8_1 : ReplayLeaf 39 6 := (decodeReplayLeaf 16 981127893614403399716413803407944649812507079075487404310522814266168533813022791268989198764399840805253439379170673896792690639286005392127115440209045256575150559252793675772252500817181751775012101063837803486960117574745063885869052097904770 (-2125598458098073903197/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p15_8_2 : ReplayLeaf 39 6 := (decodeReplayLeaf 16 902514165346054328240927553660924899271006887710139890864736912462490046814531093145665219701001563328977305081714954744622980626406395285595571704383886715085359190326473585187813115402217970128701253936303712917680488785639146216908660356415745 (-1073755505526809270643/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p15_8_3 : ReplayLeaf 39 6 := (decodeReplayLeaf 16 351376465067842430648040460002415954302465762256173922168221238164886761980603944953360715798512968974349339579691812991163712411585927056552714587614973495391588624349127707152085839195714476841013174887426411352848484619976219901541553709515009 (-105391168157188292211/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p15_8_4 : ReplayLeaf 39 6 := (decodeReplayLeaf 16 1920351613543254404310058865789672935114805388455444259629819223500704715668125277677751162203526207173634374293735932669746708221956561777665261152150489376003941520801375772346593009881043754740091590023344726998771210387830622390601438791921793 (-263333001861092209743/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p15_8_5 : ReplayLeaf 39 6 := (decodeReplayLeaf 16 1403651394742277457376416674903333984273780216145471774934096927188437680272278906784194631479658160109077809506414392362860742747090836800636264596165764354464310296610498369989630915121983128359490529595406435776306172299917790148300190640713987 (-2151938664289242307869/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p15_8_6 : ReplayLeaf 39 6 := (decodeReplayLeaf 16 3172250225302030867236908455031330701829898520678066913986717922075781528582277290297866191889881574800195547075197444564331907125434325396267053560675576847356716937526629416699763339567822438931083953977019064384521181858518001898036261952753793 (-25393634092297565061/6250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p15_8_7 : ReplayLeaf 39 6 := (decodeReplayLeaf 16 3522105991656625226413451961782919950348419468007590775891299530096361159230355300623645157645342782199376944280541202620179547953622885858157330166032616992706086061666779661864786579359349473322186151407005941561026756788566000605004406639607938 (-536909733071113269/125000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p15_8 : ChartTree 39 6 :=
  .split 1 true
    (.split 0 true
      (.split 0 false
        (.split 1 false
          (.leaf leaf_Hlawka330_advB1Span2Cap64p15_8_0)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p15_8_1))
        (.split 1 false
          (.leaf leaf_Hlawka330_advB1Span2Cap64p15_8_2)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p15_8_3)))
      (.split 0 false
        (.leaf leaf_Hlawka330_advB1Span2Cap64p15_8_4)
        (.split 1 false
          (.leaf leaf_Hlawka330_advB1Span2Cap64p15_8_5)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p15_8_6))))
    (.leaf leaf_Hlawka330_advB1Span2Cap64p15_8_7)

private theorem support_Hlawka330_advB1Span2Cap64p15_8 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p15_8.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p15_8_0_valid : leaf_Hlawka330_advB1Span2Cap64p15_8_0.Valid model_Hlawka330_advB1Span2Cap64p15_8 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p15_8) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p15_8_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p15_8_1_valid : leaf_Hlawka330_advB1Span2Cap64p15_8_1.Valid model_Hlawka330_advB1Span2Cap64p15_8 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p15_8) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p15_8_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p15_8_2_valid : leaf_Hlawka330_advB1Span2Cap64p15_8_2.Valid model_Hlawka330_advB1Span2Cap64p15_8 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p15_8) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p15_8_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p15_8_3_valid : leaf_Hlawka330_advB1Span2Cap64p15_8_3.Valid model_Hlawka330_advB1Span2Cap64p15_8 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p15_8) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p15_8_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p15_8_4_valid : leaf_Hlawka330_advB1Span2Cap64p15_8_4.Valid model_Hlawka330_advB1Span2Cap64p15_8 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p15_8) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p15_8_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p15_8_5_valid : leaf_Hlawka330_advB1Span2Cap64p15_8_5.Valid model_Hlawka330_advB1Span2Cap64p15_8 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p15_8) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p15_8_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p15_8_6_valid : leaf_Hlawka330_advB1Span2Cap64p15_8_6.Valid model_Hlawka330_advB1Span2Cap64p15_8 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p15_8) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p15_8_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p15_8_7_valid : leaf_Hlawka330_advB1Span2Cap64p15_8_7.Valid model_Hlawka330_advB1Span2Cap64p15_8 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p15_8) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p15_8_7 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p15_8 : tree_Hlawka330_advB1Span2Cap64p15_8.Valid model_Hlawka330_advB1Span2Cap64p15_8 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p15_8_0_valid,leaf_Hlawka330_advB1Span2Cap64p15_8_1_valid⟩,⟨leaf_Hlawka330_advB1Span2Cap64p15_8_2_valid,leaf_Hlawka330_advB1Span2Cap64p15_8_3_valid⟩⟩,⟨leaf_Hlawka330_advB1Span2Cap64p15_8_4_valid,⟨leaf_Hlawka330_advB1Span2Cap64p15_8_5_valid,leaf_Hlawka330_advB1Span2Cap64p15_8_6_valid⟩⟩⟩,leaf_Hlawka330_advB1Span2Cap64p15_8_7_valid⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p15_8 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p15_8.orders model_Hlawka330_advB1Span2Cap64p15_8.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p15_8,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p15_8.orders model_Hlawka330_advB1Span2Cap64p15_8.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p15_8.orders model_Hlawka330_advB1Span2Cap64p15_8.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p15_8.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p15_0_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p15_0_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p15_0_4_valid
    · exact cap_Hlawka330_advB1Span2Cap64p15_0_5_valid
    · exact cap_Hlawka330_advB1Span2Cap64p15_0_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p15_0_3_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p15_8.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p15_8.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p15_8,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p15_8.signs i (model_Hlawka330_advB1Span2Cap64p15_8.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p15_8 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p15_8,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p15_8 valid_Hlawka330_advB1Span2Cap64p15_8
private def model_Hlawka330_advB1Span2Cap64p15_9 : ChartReplay 128 16 5 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![true,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 843116764998464649572732149107368624368203137636175429191447557324731263838012451435645233985661581969036586329731154618066042944233523819536291022719252190158862736261763572344017782867266331178451393166528178696014926152551309959186913317519884241270961346514436327682889510292762579419713705061468010563157722200886974382663633847186036864483901146494851748891870138688201896153430115865182804628332608361839705 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p15_3_0,cap_Hlawka330_advB1Span2Cap64p15_0_0,cap_Hlawka330_advB1Span2Cap64p15_0_2,cap_Hlawka330_advB1Span2Cap64p15_0_1,cap_Hlawka330_advB1Span2Cap64p15_0_3]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p15_9_0 : ReplayLeaf 16 5 := (decodeReplayLeaf 16 2737427649693503529109653318081729069165862873547956471787324226787968624369673345566880586568249238920230996680731284960741922787312085544925196327877780244840644123740744325016704926587738205661367409299096376603023824346877892734805657346150530 (-537386491378695746343/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p15_9_1 : ReplayLeaf 16 5 := (decodeReplayLeaf 16 2497147208232834875916670130708036617094457450391004753921844347211740635917032139341428883659338460336956267910578894474865195914530486842948901139559112460318070186856686450589480842065582269234091451102011615132438931818553480427933274492444802 (-1046424677394938319717/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p15_9_2 : ReplayLeaf 16 5 := (decodeReplayLeaf 16 3243621135455841253701652272989654077876590469614903205642871443229653111254464800963357017538120351674464865959539658553380861387049684055853580816822710727089083292246222033771198857781364182213352459128036079736727158957752883089406183613800578 (-20688567986810061/5000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p15_9_3 : ReplayLeaf 16 5 := (decodeReplayLeaf 16 3607097076650602987119536001880513294715185124412185375553363704415031671568954321381609757939154844260277156337590951361548160236782804970721752275966110252406172575587286154020610393922568888532590055304168007590077373987342779391907910600654978 (-101429104443217143/24414062500000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p15_9 : ChartTree 16 5 :=
  .split 0 true
    (.split 1 true
      (.split 1 false
        (.leaf leaf_Hlawka330_advB1Span2Cap64p15_9_0)
        (.leaf leaf_Hlawka330_advB1Span2Cap64p15_9_1))
      (.leaf leaf_Hlawka330_advB1Span2Cap64p15_9_2))
    (.leaf leaf_Hlawka330_advB1Span2Cap64p15_9_3)

private theorem support_Hlawka330_advB1Span2Cap64p15_9 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p15_9.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p15_9_0_valid : leaf_Hlawka330_advB1Span2Cap64p15_9_0.Valid model_Hlawka330_advB1Span2Cap64p15_9 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p15_9) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p15_9_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p15_9_1_valid : leaf_Hlawka330_advB1Span2Cap64p15_9_1.Valid model_Hlawka330_advB1Span2Cap64p15_9 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p15_9) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p15_9_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p15_9_2_valid : leaf_Hlawka330_advB1Span2Cap64p15_9_2.Valid model_Hlawka330_advB1Span2Cap64p15_9 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p15_9) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p15_9_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p15_9_3_valid : leaf_Hlawka330_advB1Span2Cap64p15_9_3.Valid model_Hlawka330_advB1Span2Cap64p15_9 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p15_9) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p15_9_3 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p15_9 : tree_Hlawka330_advB1Span2Cap64p15_9.Valid model_Hlawka330_advB1Span2Cap64p15_9 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p15_9_0_valid,leaf_Hlawka330_advB1Span2Cap64p15_9_1_valid⟩,leaf_Hlawka330_advB1Span2Cap64p15_9_2_valid⟩,leaf_Hlawka330_advB1Span2Cap64p15_9_3_valid⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p15_9 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p15_9.orders model_Hlawka330_advB1Span2Cap64p15_9.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p15_9,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p15_9.orders model_Hlawka330_advB1Span2Cap64p15_9.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p15_9.orders model_Hlawka330_advB1Span2Cap64p15_9.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p15_9.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p15_3_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p15_0_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p15_0_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p15_0_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p15_0_3_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p15_9.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p15_9.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p15_9,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p15_9.signs i (model_Hlawka330_advB1Span2Cap64p15_9.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p15_9 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p15_9,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p15_9 valid_Hlawka330_advB1Span2Cap64p15_9
private def cap_Hlawka330_advB1Span2Cap64p15_10_7 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3620062366633/5000000000000:ℚ),(13825311/50000000:ℚ),(9632677/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p15_10_7_valid : cap_Hlawka330_advB1Span2Cap64p15_10_7.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p15_10_7) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(3814654702979/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(3814654702979/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p15_10_8 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2909255266633/5000000000000:ℚ),(24705397/50000000:ℚ),(17161367/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p15_10_8_valid : cap_Hlawka330_advB1Span2Cap64p15_10_8.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p15_10_8) (p:=(67/20:ℚ)) (caps:=![⟨(3814654702979/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(3814654702979/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB1Span2Cap64p15_10 : ChartReplay 128 85 9 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 4948909287829206021669356133411037372874538494704703011492527249872883885865242217018920099989961500604521045607197939129301210747492783979026439334241386096048661216762679237905093376999345611994514289081404639979095641900347060425581040160905914151846240219586882557181547573042173465005765476301408389308163086624288940383203044136156828530311919559942619367380614222349847846715974538815772220465840187048572599824302579317491633818483906893961758428473159954978853424056823410549455561803797338303628702548605763492461494185615320336462864217377055187253589264552282974708235905712411581946389156680309105550070240959431606479292659419592761620423673759825143123440714324959722082749374023658210201383718963430450551175452464969045556549413378922205196406222736802709011781958151611693483291978108995315007260763430527225215830323297240986283601561816937615291342883798800310582767637804758909164829061057654131476335236272796907588275772970763769677794917094514653835362385267032942446453879541919375696365646117080284279448953980989169799962010629092494523700211751170127590602436967727921139435659488642935020028940425242609999330169422783026969947923773099997330239456056428440262972825900468049007007107091201445928718821969203985716317174285687481806662040744380385535896416620196359225713770451181907688941365387294220462100477800603985131524522718752058701980217241594548215033233267965753374407675781344810045538202160440365237318113518080386238793001439238293733174893255375883404255742755563891996554369883731972805938641572563204650975274146023928890841572362923235568752474987994950643081290958267887984343625375733496752783251582907724225644974105505352512314913264498239212431983978876118848852175754319900257328001777624472176423678223028871231266097361103263130614407609443562343502331109698788574906773007920250329687669780035333172866395612460078294854218611509258685102374267369189516855732799364693202617645101322866114554576669847055958365090303641337903962527052561936176411670318754331891828343130830768316628086230047439562322052277223866532017345203762066609894268509332014424869377365932300985497667853796370381718134850970243683621779358055629993793837952683325472569 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p15_0_0,cap_Hlawka330_advB1Span2Cap64p15_0_2,cap_Hlawka330_advB1Span2Cap64p15_6_5,cap_Hlawka330_advB1Span2Cap64p15_0_5,cap_Hlawka330_advB1Span2Cap64p15_0_1,cap_Hlawka330_advB1Span2Cap64p15_0_3,cap_Hlawka330_advB1Span2Cap64p15_0_4,cap_Hlawka330_advB1Span2Cap64p15_10_7,cap_Hlawka330_advB1Span2Cap64p15_10_8]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p15_10_0 : ReplayLeaf 85 9 := (decodeReplayLeaf 16 261458108111938162338929749462649541499627868603548888265394046430482501134568571340399030138121123334054820072386600131948961711660648117025099702394060072140589978602955355600796319826628470511615630070999068236535865167278190296021422897103104 (-1054273074735148362729/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p15_10_1 : ReplayLeaf 85 9 := (decodeReplayLeaf 16 1414739156679176220711291488903829351247685088852565599465095405431173018786761747816398587694988218286284522189920059782248217146348901244992185818012162122826967334728558450560520613061660708689465401201303075508248010081775592319424678689099906 (-1057467920673512023011/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p15_10_2 : ReplayLeaf 85 9 := (decodeReplayLeaf 16 385134303964619969965406206414687851563858650207280260815981669034624506786934260935642434514017661183538616941332172818187052129756724744574314002995774504916825088362109764855494855181852183746010196977266229986781705161028300548195131151483136 (-26765383599780952437/6250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p15_10_3 : ReplayLeaf 85 9 := (decodeReplayLeaf 16 547795436903105655215400510722323068332813170697946545235219927843778529721733422934570938356871429059611167309442514239395246377147117897393850997258287417275845510248942410250739882820131874526117954161394328577917772293839979491610388556296448 (-2139877379509626793767/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p15_10_4 : ReplayLeaf 85 9 := (decodeReplayLeaf 16 544749951545544970941152959071486308233705444640262387307225178023582172887058615410930890452863487467515939736402345149113859015940992706986955038014487057008684397600366197792675316215960171632908963154741148578094464675231927740440794103419136 (-2108524801606670015043/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p15_10_5 : ReplayLeaf 85 9 := (decodeReplayLeaf 16 793480877094113486077570336213311840482819888656466426404219942991717334457040356113005950867781716123203787270869466969587990641131859621135259995180796947988761850201682883236394593935620810342304111845526144895791020249217535084437223531466880 (-83708576222333624517/20000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p15_10_6 : ReplayLeaf 85 9 := (decodeReplayLeaf 16 2378818239016694358466544661451222424080959307608339660680311729261736792374432890441951503737155295849495327021310951467627912107537970720041418446074084485263191903702420241641785822107106335965591657609152236436535270883525811546758908110962949 (-1059735890302617172479/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p15_10_7 : ReplayLeaf 85 9 := (decodeReplayLeaf 16 909815042070636116748899042789519560612390380598477290228964451268489729911217523285573084392975836212082847738271819324967337177206009581163248629248767866096015103535407626128147257515031523625892195622004053956589713002330550399193023821992066 (-25914722846856086913/6250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p15_10_8 : ReplayLeaf 85 9 := (decodeReplayLeaf 16 1453492067700260252347547714172863806091386518223814850457057764667906971147209241295763715779796240908496357981602584092427122306617018638668277183574312836875298249438697426078715739649191818946028658177458922164784052956918349288795302756090115 (-2094334691577083580909/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p15_10_9 : ReplayLeaf 85 9 := (decodeReplayLeaf 16 1469285989198614296088251511786016002907958518504986080355846455002158755231842012038871281925330769711358683726334366145911464234524176998072251810568046726222971102604331828137046857591024952804817860607455024876810797936378607122057947310674053 (-1065918819950177483787/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p15_10_10 : ReplayLeaf 85 9 := (decodeReplayLeaf 16 2715342925422491849219962159428505535694207398435972617816307360730538459668669771699325810191297635676852170823019493884588632739400341757414083640484126202249987205156476231455331219553519040827490783038058321809112758950605152815606089089765506 (-171331512466551057/40000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p15_10_11 : ReplayLeaf 85 9 := (decodeReplayLeaf 16 2497645642311692737342975492473355348978105965491166144588781286319556432886709854478867792437976619539718308468251809972715819972164422255948391913050652973166562293429895552639860298592964840915063805584244834117741589273341335121234912847856131 (-52089046252629891/12500000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p15_10_12 : ReplayLeaf 85 9 := (decodeReplayLeaf 16 1854907370061431210770813811848574924501960191518180910160007445027737050532861691040645926002921541041142260134492798037917131202335729475567033207485753803596334696464541435255293161536479410709078135268039092596125489421527079220226896815595650 (-2121307253721489270381/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p15_10_13 : ReplayLeaf 85 9 := (decodeReplayLeaf 16 1377616054248304078372301311573732204741077491494073090219600579351338932629741447346234189828614108866418477759776116040568680167709717398272848838335475293623981692297569186838015320247564143744593427769572389789245062994349880175722137098551552 (-133540244181937561821/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p15_10_14 : ReplayLeaf 85 9 := (decodeReplayLeaf 16 2285571162371420712745996753302767758110531594306557944702058534943581910707245189300841278020196783364698847759043539392791502721752529850032055929165526301683942064754491161434082363346746294486272708536827038109749707026779252677123519884337280 (-2075831838359786422773/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p15_10_15 : ReplayLeaf 85 9 := (decodeReplayLeaf 16 2498742270216587863878266599287528309172348110027698156591177848051223569854261887765533198168000884354354513444591060461096998586139030965551436583528062567478927386418866724924073434217110460999757975812124118077182757397598325569374677902241922 (-1042123793478084273/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p15_10_16 : ReplayLeaf 85 9 := (decodeReplayLeaf 16 572550180015857959001742870501393750006337180007349878954014601130689757300411292387815259530528365598046196668691905959741184603277469733879761955921346763164478421560629693325515229336767339582947955667473970534054192943085131738655669508112899 (-1068374531143990960629/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p15_10 : ChartTree 85 9 :=
  .split 1 true
    (.split 0 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_Hlawka330_advB1Span2Cap64p15_10_0)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p15_10_1))
        (.split 0 false
          (.split 2 false
            (.leaf leaf_Hlawka330_advB1Span2Cap64p15_10_2)
            (.split 2 true
              (.leaf leaf_Hlawka330_advB1Span2Cap64p15_10_3)
              (.leaf leaf_Hlawka330_advB1Span2Cap64p15_10_4)))
          (.leaf leaf_Hlawka330_advB1Span2Cap64p15_10_5)))
      (.split 1 false
        (.leaf leaf_Hlawka330_advB1Span2Cap64p15_10_6)
        (.split 0 false
          (.leaf leaf_Hlawka330_advB1Span2Cap64p15_10_7)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p15_10_8))))
    (.split 1 false
      (.leaf leaf_Hlawka330_advB1Span2Cap64p15_10_9)
      (.split 2 false
        (.split 2 true
          (.leaf leaf_Hlawka330_advB1Span2Cap64p15_10_10)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p15_10_11))
        (.split 2 true
          (.split 0 true
            (.split 0 false
              (.split 1 false
                (.leaf leaf_Hlawka330_advB1Span2Cap64p15_10_12)
                (.leaf leaf_Hlawka330_advB1Span2Cap64p15_10_13))
              (.leaf leaf_Hlawka330_advB1Span2Cap64p15_10_14))
            (.leaf leaf_Hlawka330_advB1Span2Cap64p15_10_15))
          (.leaf leaf_Hlawka330_advB1Span2Cap64p15_10_16))))

private theorem support_Hlawka330_advB1Span2Cap64p15_10 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p15_10.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p15_10_0_valid : leaf_Hlawka330_advB1Span2Cap64p15_10_0.Valid model_Hlawka330_advB1Span2Cap64p15_10 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p15_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p15_10_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p15_10_1_valid : leaf_Hlawka330_advB1Span2Cap64p15_10_1.Valid model_Hlawka330_advB1Span2Cap64p15_10 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p15_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p15_10_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p15_10_2_valid : leaf_Hlawka330_advB1Span2Cap64p15_10_2.Valid model_Hlawka330_advB1Span2Cap64p15_10 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p15_10) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false) leaf_Hlawka330_advB1Span2Cap64p15_10_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p15_10_3_valid : leaf_Hlawka330_advB1Span2Cap64p15_10_3.Valid model_Hlawka330_advB1Span2Cap64p15_10 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p15_10) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 false true).bisect 2 true false) leaf_Hlawka330_advB1Span2Cap64p15_10_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p15_10_4_valid : leaf_Hlawka330_advB1Span2Cap64p15_10_4.Valid model_Hlawka330_advB1Span2Cap64p15_10 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p15_10) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 false true).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p15_10_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p15_10_5_valid : leaf_Hlawka330_advB1Span2Cap64p15_10_5.Valid model_Hlawka330_advB1Span2Cap64p15_10 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p15_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p15_10_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p15_10_6_valid : leaf_Hlawka330_advB1Span2Cap64p15_10_6.Valid model_Hlawka330_advB1Span2Cap64p15_10 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p15_10) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p15_10_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p15_10_7_valid : leaf_Hlawka330_advB1Span2Cap64p15_10_7.Valid model_Hlawka330_advB1Span2Cap64p15_10 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p15_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p15_10_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p15_10_8_valid : leaf_Hlawka330_advB1Span2Cap64p15_10_8.Valid model_Hlawka330_advB1Span2Cap64p15_10 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p15_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p15_10_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p15_10_9_valid : leaf_Hlawka330_advB1Span2Cap64p15_10_9.Valid model_Hlawka330_advB1Span2Cap64p15_10 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p15_10) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p15_10_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p15_10_10_valid : leaf_Hlawka330_advB1Span2Cap64p15_10_10.Valid model_Hlawka330_advB1Span2Cap64p15_10 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p15_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true false) leaf_Hlawka330_advB1Span2Cap64p15_10_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p15_10_11_valid : leaf_Hlawka330_advB1Span2Cap64p15_10_11.Valid model_Hlawka330_advB1Span2Cap64p15_10 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p15_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p15_10_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p15_10_12_valid : leaf_Hlawka330_advB1Span2Cap64p15_10_12.Valid model_Hlawka330_advB1Span2Cap64p15_10 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p15_10) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p15_10_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p15_10_13_valid : leaf_Hlawka330_advB1Span2Cap64p15_10_13.Valid model_Hlawka330_advB1Span2Cap64p15_10 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p15_10) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p15_10_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p15_10_14_valid : leaf_Hlawka330_advB1Span2Cap64p15_10_14.Valid model_Hlawka330_advB1Span2Cap64p15_10 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p15_10) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p15_10_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p15_10_15_valid : leaf_Hlawka330_advB1Span2Cap64p15_10_15.Valid model_Hlawka330_advB1Span2Cap64p15_10 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p15_10) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p15_10_15 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p15_10_16_valid : leaf_Hlawka330_advB1Span2Cap64p15_10_16.Valid model_Hlawka330_advB1Span2Cap64p15_10 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p15_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p15_10_16 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p15_10 : tree_Hlawka330_advB1Span2Cap64p15_10.Valid model_Hlawka330_advB1Span2Cap64p15_10 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p15_10_0_valid,leaf_Hlawka330_advB1Span2Cap64p15_10_1_valid⟩,⟨⟨leaf_Hlawka330_advB1Span2Cap64p15_10_2_valid,⟨leaf_Hlawka330_advB1Span2Cap64p15_10_3_valid,leaf_Hlawka330_advB1Span2Cap64p15_10_4_valid⟩⟩,leaf_Hlawka330_advB1Span2Cap64p15_10_5_valid⟩⟩,⟨leaf_Hlawka330_advB1Span2Cap64p15_10_6_valid,⟨leaf_Hlawka330_advB1Span2Cap64p15_10_7_valid,leaf_Hlawka330_advB1Span2Cap64p15_10_8_valid⟩⟩⟩,⟨leaf_Hlawka330_advB1Span2Cap64p15_10_9_valid,⟨⟨leaf_Hlawka330_advB1Span2Cap64p15_10_10_valid,leaf_Hlawka330_advB1Span2Cap64p15_10_11_valid⟩,⟨⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p15_10_12_valid,leaf_Hlawka330_advB1Span2Cap64p15_10_13_valid⟩,leaf_Hlawka330_advB1Span2Cap64p15_10_14_valid⟩,leaf_Hlawka330_advB1Span2Cap64p15_10_15_valid⟩,leaf_Hlawka330_advB1Span2Cap64p15_10_16_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p15_10 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p15_10.orders model_Hlawka330_advB1Span2Cap64p15_10.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p15_10,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p15_10.orders model_Hlawka330_advB1Span2Cap64p15_10.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p15_10.orders model_Hlawka330_advB1Span2Cap64p15_10.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p15_10.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p15_0_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p15_0_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p15_6_5_valid
    · exact cap_Hlawka330_advB1Span2Cap64p15_0_5_valid
    · exact cap_Hlawka330_advB1Span2Cap64p15_0_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p15_0_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p15_0_4_valid
    · exact cap_Hlawka330_advB1Span2Cap64p15_10_7_valid
    · exact cap_Hlawka330_advB1Span2Cap64p15_10_8_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p15_10.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p15_10.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p15_10,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p15_10.signs i (model_Hlawka330_advB1Span2Cap64p15_10.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p15_10 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p15_10,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p15_10 valid_Hlawka330_advB1Span2Cap64p15_10
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (67/20 : ℝ)≤p) (hb : p≤(17/5 : ℝ))
    (i : Fin 11) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 11 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,2,0]]]
    let S : Fin 11 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![false,false,false]],![![true,true,true],![true,true,false],![true,true,false]],![![true,true,true],![true,true,false],![true,true,false]],![![true,true,true],![true,true,false],![true,false,false]],![![true,true,true],![true,true,false],![false,true,false]],![![true,true,true],![true,true,false],![false,false,false]],![![true,true,true],![true,true,false],![true,true,false]],![![true,true,true],![true,true,false],![false,true,false]],![![true,true,true],![true,true,false],![true,false,false]],![![true,true,true],![true,true,false],![false,false,false]],![![true,true,true],![true,true,false],![true,true,false]]]
    OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p15_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p15_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p15_2 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p15_3 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p15_4 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p15_5 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p15_6 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p15_7 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p15_8 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p15_9 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p15_10 p ha hb X h

#print axioms solution
