-- Prove2me | solution 1 for Hlawka330.advB1Span2Cap64p36
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:58:35.326755+00:00
-- url     : https://prove2.me/submissions/1f1bc2d6-a0bc-4937-9a80-c678d9dd380b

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
private def cap_Hlawka330_advB1Span2Cap64p36_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(354013/6250000:ℚ),(22987139/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p36_0_0_valid : cap_Hlawka330_advB1Span2Cap64p36_0_0.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p36_0_0) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p36_0_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4133853441633/5000000000000:ℚ),(40310071/100000000:ℚ),(10962581/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p36_0_1_valid : cap_Hlawka330_advB1Span2Cap64p36_0_1.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p36_0_1) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p36_0_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(64591459901/78125000000:ℚ),(40310071/100000000:ℚ),(83119/1562500:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p36_0_2_valid : cap_Hlawka330_advB1Span2Cap64p36_0_2.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p36_0_2) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p36_0_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3348060216633/5000000000000:ℚ),(9632677/25000000:ℚ),(9632677/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p36_0_3_valid : cap_Hlawka330_advB1Span2Cap64p36_0_3.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p36_0_3) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p36_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(354013/6250000:ℚ),(354013/6250000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p36_0_4_valid : cap_Hlawka330_advB1Span2Cap64p36_0_4.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p36_0_4) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p36_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(64591459901/78125000000:ℚ),(83119/1562500:ℚ),(40310071/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p36_0_5_valid : cap_Hlawka330_advB1Span2Cap64p36_0_5.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p36_0_5) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB1Span2Cap64p36_0 : ChartReplay 128 24 6 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 1086659877261017564762462210013074066316287604406521234278464161930865646796378885362330353521290668104289158506414503231181403756935885600480141348161306011981009167562200229849756951101036126099407617097423233226461028150587849258056217533414104215479286017371731995374900111350356113256014557160341112352000588205999009226473330005171762116644522505573068131402351421175281344049915253347111198662612067264978017195415637576986000795301715487073056105231885646618261255238448749441014215976454432335231921085053858795287847603244482279173785277490114594245934456040196554522076901138870567490037885788090586951866313492 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p36_0_0,cap_Hlawka330_advB1Span2Cap64p36_0_1,cap_Hlawka330_advB1Span2Cap64p36_0_2,cap_Hlawka330_advB1Span2Cap64p36_0_3,cap_Hlawka330_advB1Span2Cap64p36_0_4,cap_Hlawka330_advB1Span2Cap64p36_0_5]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p36_0_0 : ReplayLeaf 24 6 := (decodeReplayLeaf 16 2894493458974066812973535508685475120559056139723859366375869512138912928630260369001321159263844136055981768008861271901967184453149979518510208974249712037842418096064077945292319635703212153165530560403568816737173567009328701687673308035707009 (-2117501298455635767573/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p36_0_1 : ReplayLeaf 24 6 := (decodeReplayLeaf 16 3045520990481687102083163838863737303800100005497603542529145801187037059304851808388649709471128850467744257390408657208045251949565756893102698711983960227140721257557131988355804457661068930399933062594957444903430894622910967910193691909681409 (-2149676383494891442539/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p36_0_2 : ReplayLeaf 24 6 := (decodeReplayLeaf 16 2474724525027187707058075368957166288597246526033707203727394141414159254893808647938521266377811027939075416899408572106426758527005592506161029865276870430722904586733698273904713445560289881606081581223596338547906604022784166788278270378623111 (-1057708314777631551663/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p36_0_3 : ReplayLeaf 24 6 := (decodeReplayLeaf 16 2185028418387839917667975178363844038062379063030455127239753925555126124987843540541596124623241501200906041258055562587443163654114929430336483024671814149157687451711024013814667559508412690710627672461856063959409126737142221011455203347234945 (-33420646920848625939/7812500000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p36_0_4 : ReplayLeaf 24 6 := (decodeReplayLeaf 16 1718597396659883028964795457181274900274890155546227624943125887044384207003150295455076350765022791505277370037397690914824653082660217044130799401170086203110344341633888447223355257595818874981874666809132628994317592114176663064991169526796545 (-1074991793636437596621/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p36_0_5 : ReplayLeaf 24 6 := (decodeReplayLeaf 16 2162288952402768443578411552460178687961706475876873828850619103260055191133391482797429907717601144434330157993293082887086977226770471165163019523145550753406927273738104304448997936837737970113400008542461839418583989180151123944054851537600648 (-2133199782240406726911/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p36_0_6 : ReplayLeaf 24 6 := (decodeReplayLeaf 16 2047863662839246054653806874090435176954023591052540332973244365101435177232612515783569277980574193693454530796925697139390600228504028173186804115197022642700400886733912140278957524225976694090500107421906953710772448517360788622885074247573642 (-1061176453453322874507/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p36_0_7 : ReplayLeaf 24 6 := (decodeReplayLeaf 16 1902512747462379698793793143616151061565292845819746340423811314719806280266035069380779965430403356297806122220041114181554737219297594846751838166629490068002462899165862621805973753566487658838491962730287846133581370839237867211701509534061059 (-531064693891295466147/125000000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p36_0 : ChartTree 24 6 :=
  .split 1 false
    (.split 0 false
      (.leaf leaf_Hlawka330_advB1Span2Cap64p36_0_0)
      (.leaf leaf_Hlawka330_advB1Span2Cap64p36_0_1))
    (.split 1 true
      (.leaf leaf_Hlawka330_advB1Span2Cap64p36_0_2)
      (.split 2 true
        (.split 2 false
          (.split 0 false
            (.leaf leaf_Hlawka330_advB1Span2Cap64p36_0_3)
            (.leaf leaf_Hlawka330_advB1Span2Cap64p36_0_4))
          (.leaf leaf_Hlawka330_advB1Span2Cap64p36_0_5))
        (.split 2 false
          (.leaf leaf_Hlawka330_advB1Span2Cap64p36_0_6)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p36_0_7))))

private theorem support_Hlawka330_advB1Span2Cap64p36_0 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p36_0.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p36_0_0_valid : leaf_Hlawka330_advB1Span2Cap64p36_0_0.Valid model_Hlawka330_advB1Span2Cap64p36_0 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p36_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p36_0_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p36_0_1_valid : leaf_Hlawka330_advB1Span2Cap64p36_0_1.Valid model_Hlawka330_advB1Span2Cap64p36_0 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p36_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p36_0_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p36_0_2_valid : leaf_Hlawka330_advB1Span2Cap64p36_0_2.Valid model_Hlawka330_advB1Span2Cap64p36_0 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p36_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false) leaf_Hlawka330_advB1Span2Cap64p36_0_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p36_0_3_valid : leaf_Hlawka330_advB1Span2Cap64p36_0_3.Valid model_Hlawka330_advB1Span2Cap64p36_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p36_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 2 false false).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p36_0_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p36_0_4_valid : leaf_Hlawka330_advB1Span2Cap64p36_0_4.Valid model_Hlawka330_advB1Span2Cap64p36_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p36_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 2 false false).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p36_0_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p36_0_5_valid : leaf_Hlawka330_advB1Span2Cap64p36_0_5.Valid model_Hlawka330_advB1Span2Cap64p36_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p36_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB1Span2Cap64p36_0_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p36_0_6_valid : leaf_Hlawka330_advB1Span2Cap64p36_0_6.Valid model_Hlawka330_advB1Span2Cap64p36_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p36_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 2 false false) leaf_Hlawka330_advB1Span2Cap64p36_0_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p36_0_7_valid : leaf_Hlawka330_advB1Span2Cap64p36_0_7.Valid model_Hlawka330_advB1Span2Cap64p36_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p36_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 2 false true) leaf_Hlawka330_advB1Span2Cap64p36_0_7 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p36_0 : tree_Hlawka330_advB1Span2Cap64p36_0.Valid model_Hlawka330_advB1Span2Cap64p36_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_Hlawka330_advB1Span2Cap64p36_0_0_valid,leaf_Hlawka330_advB1Span2Cap64p36_0_1_valid⟩,⟨leaf_Hlawka330_advB1Span2Cap64p36_0_2_valid,⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p36_0_3_valid,leaf_Hlawka330_advB1Span2Cap64p36_0_4_valid⟩,leaf_Hlawka330_advB1Span2Cap64p36_0_5_valid⟩,⟨leaf_Hlawka330_advB1Span2Cap64p36_0_6_valid,leaf_Hlawka330_advB1Span2Cap64p36_0_7_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p36_0 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p36_0.orders model_Hlawka330_advB1Span2Cap64p36_0.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p36_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p36_0.orders model_Hlawka330_advB1Span2Cap64p36_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p36_0.orders model_Hlawka330_advB1Span2Cap64p36_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p36_0.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p36_0_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p36_0_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p36_0_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p36_0_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p36_0_4_valid
    · exact cap_Hlawka330_advB1Span2Cap64p36_0_5_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p36_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p36_0.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p36_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p36_0.signs i (model_Hlawka330_advB1Span2Cap64p36_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p36_0 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p36_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p36_0 valid_Hlawka330_advB1Span2Cap64p36_0

private def model_Hlawka330_advB1Span2Cap64p36_1 : ChartReplay 128 1 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,false,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 15944967590564703977372268 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p36_1_0 : ReplayLeaf 1 0 := (decodeReplayLeaf 14 181085245950203077840614579063611475784711197332210172209433745794590244940519463952173130445468119410670881387187741400249928152835231353638582716223859700233197045854954244255620345934023609968555995335390502559745 (-15636930639545935771/3906250000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p36_1 : ChartTree 1 0 :=
  .leaf leaf_Hlawka330_advB1Span2Cap64p36_1_0

private theorem support_Hlawka330_advB1Span2Cap64p36_1 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p36_1.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p36_1_0_valid : leaf_Hlawka330_advB1Span2Cap64p36_1_0.Valid model_Hlawka330_advB1Span2Cap64p36_1 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p36_1) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB1Span2Cap64p36_1_0 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p36_1 : tree_Hlawka330_advB1Span2Cap64p36_1.Valid model_Hlawka330_advB1Span2Cap64p36_1 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB1Span2Cap64p36_1_0_valid

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p36_1 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,false,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p36_1.orders model_Hlawka330_advB1Span2Cap64p36_1.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p36_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p36_1.orders model_Hlawka330_advB1Span2Cap64p36_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p36_1.orders model_Hlawka330_advB1Span2Cap64p36_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p36_1.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB1Span2Cap64p36_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p36_1.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p36_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p36_1.signs i (model_Hlawka330_advB1Span2Cap64p36_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p36_1 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p36_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p36_1 valid_Hlawka330_advB1Span2Cap64p36_1

private def model_Hlawka330_advB1Span2Cap64p36_2 : ChartReplay 128 1 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 15944967590564703977372268 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p36_2_0 : ReplayLeaf 1 0 := (decodeReplayLeaf 14 171359119825889143385096530688150628981279461787397402790581836364743597457276431903403104845178942768435207685850498979370588767874082782552868785156782878425135249220167980718114869245825976488754930478659546476578 (-1000763539616481055449/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p36_2 : ChartTree 1 0 :=
  .leaf leaf_Hlawka330_advB1Span2Cap64p36_2_0

private theorem support_Hlawka330_advB1Span2Cap64p36_2 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p36_2.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p36_2_0_valid : leaf_Hlawka330_advB1Span2Cap64p36_2_0.Valid model_Hlawka330_advB1Span2Cap64p36_2 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p36_2) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB1Span2Cap64p36_2_0 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p36_2 : tree_Hlawka330_advB1Span2Cap64p36_2.Valid model_Hlawka330_advB1Span2Cap64p36_2 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB1Span2Cap64p36_2_0_valid

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p36_2 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p36_2.orders model_Hlawka330_advB1Span2Cap64p36_2.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p36_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p36_2.orders model_Hlawka330_advB1Span2Cap64p36_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p36_2.orders model_Hlawka330_advB1Span2Cap64p36_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p36_2.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB1Span2Cap64p36_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p36_2.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p36_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p36_2.signs i (model_Hlawka330_advB1Span2Cap64p36_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p36_2 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p36_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p36_2 valid_Hlawka330_advB1Span2Cap64p36_2

private def model_Hlawka330_advB1Span2Cap64p36_3 : ChartReplay 128 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![false,false,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p36_3_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 15 462943700818840413473243356342459349982951535114087264181283563540517412810286896022587032646012704020826887310548447107043124369136184518397889066835727832979234743968762675664060239874548513931295963503134296015173147214586576896 (-1479815048588613/390625000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p36_3 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB1Span2Cap64p36_3_0

private theorem support_Hlawka330_advB1Span2Cap64p36_3 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p36_3.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p36_3_0_valid : leaf_Hlawka330_advB1Span2Cap64p36_3_0.Valid model_Hlawka330_advB1Span2Cap64p36_3 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p36_3) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB1Span2Cap64p36_3_0 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p36_3 : tree_Hlawka330_advB1Span2Cap64p36_3.Valid model_Hlawka330_advB1Span2Cap64p36_3 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB1Span2Cap64p36_3_0_valid

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p36_3 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![false,false,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p36_3.orders model_Hlawka330_advB1Span2Cap64p36_3.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p36_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p36_3.orders model_Hlawka330_advB1Span2Cap64p36_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p36_3.orders model_Hlawka330_advB1Span2Cap64p36_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p36_3.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB1Span2Cap64p36_3.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p36_3.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p36_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p36_3.signs i (model_Hlawka330_advB1Span2Cap64p36_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p36_3 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p36_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p36_3 valid_Hlawka330_advB1Span2Cap64p36_3

private def model_Hlawka330_advB1Span2Cap64p36_4 : ChartReplay 128 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![false,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p36_4_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 1946091764163916497041833124938550701418237236271282436146192345666882144941901583631831469221740829093065886900705682125223525290624471132953520548279775401118988293180309283409799149131960195907438908976640860789204077528236461530590952885047296 (-936238231713517617057/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p36_4 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB1Span2Cap64p36_4_0

private theorem support_Hlawka330_advB1Span2Cap64p36_4 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p36_4.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p36_4_0_valid : leaf_Hlawka330_advB1Span2Cap64p36_4_0.Valid model_Hlawka330_advB1Span2Cap64p36_4 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p36_4) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB1Span2Cap64p36_4_0 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p36_4 : tree_Hlawka330_advB1Span2Cap64p36_4.Valid model_Hlawka330_advB1Span2Cap64p36_4 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB1Span2Cap64p36_4_0_valid

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p36_4 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![false,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p36_4.orders model_Hlawka330_advB1Span2Cap64p36_4.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p36_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p36_4.orders model_Hlawka330_advB1Span2Cap64p36_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p36_4.orders model_Hlawka330_advB1Span2Cap64p36_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p36_4.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB1Span2Cap64p36_4.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p36_4.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p36_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p36_4.signs i (model_Hlawka330_advB1Span2Cap64p36_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p36_4 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p36_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p36_4 valid_Hlawka330_advB1Span2Cap64p36_4

private def model_Hlawka330_advB1Span2Cap64p36_5 : ChartReplay 128 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![false,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 108722317378374531686608043686445613324816960520724596642173206255080556221768 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p36_5_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 597934269084576392869594343309928054702583372718742819373719283049406723637182691894541901545150669728713239513365667563339313866980575727615123501277948634429804147002155525854403977269279238756011744626119757589349985060072925568194118048153600 (-26168584257006069201/6250000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p36_5 : ChartTree 3 0 :=
  .leaf leaf_Hlawka330_advB1Span2Cap64p36_5_0

private theorem support_Hlawka330_advB1Span2Cap64p36_5 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p36_5.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p36_5_0_valid : leaf_Hlawka330_advB1Span2Cap64p36_5_0.Valid model_Hlawka330_advB1Span2Cap64p36_5 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p36_5) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB1Span2Cap64p36_5_0 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p36_5 : tree_Hlawka330_advB1Span2Cap64p36_5.Valid model_Hlawka330_advB1Span2Cap64p36_5 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB1Span2Cap64p36_5_0_valid

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p36_5 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![false,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p36_5.orders model_Hlawka330_advB1Span2Cap64p36_5.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p36_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p36_5.orders model_Hlawka330_advB1Span2Cap64p36_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p36_5.orders model_Hlawka330_advB1Span2Cap64p36_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p36_5.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB1Span2Cap64p36_5.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p36_5.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p36_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p36_5.signs i (model_Hlawka330_advB1Span2Cap64p36_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p36_5 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p36_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p36_5 valid_Hlawka330_advB1Span2Cap64p36_5

private def model_Hlawka330_advB1Span2Cap64p36_6 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![false,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 1701226358537347759344762623562413128941286098214204 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p36_6_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 8 24734039176611492749458435050511422414178803066618980355903698588250351405092235637018339291146691801435347434696612184064 (-1018290495164728137/250000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p36_6 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB1Span2Cap64p36_6_0

private theorem support_Hlawka330_advB1Span2Cap64p36_6 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p36_6.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p36_6_0_valid : leaf_Hlawka330_advB1Span2Cap64p36_6_0.Valid model_Hlawka330_advB1Span2Cap64p36_6 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p36_6) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB1Span2Cap64p36_6_0 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p36_6 : tree_Hlawka330_advB1Span2Cap64p36_6.Valid model_Hlawka330_advB1Span2Cap64p36_6 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB1Span2Cap64p36_6_0_valid

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p36_6 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![false,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p36_6.orders model_Hlawka330_advB1Span2Cap64p36_6.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p36_6,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p36_6.orders model_Hlawka330_advB1Span2Cap64p36_6.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p36_6.orders model_Hlawka330_advB1Span2Cap64p36_6.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p36_6.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB1Span2Cap64p36_6.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p36_6.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p36_6,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p36_6.signs i (model_Hlawka330_advB1Span2Cap64p36_6.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p36_6 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p36_6,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p36_6 valid_Hlawka330_advB1Span2Cap64p36_6

private def model_Hlawka330_advB1Span2Cap64p36_7 : ChartReplay 128 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,false,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p36_7_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 2214686340050995092068374341227224305087467775776624557513998525433381061286223449341554922223197359134868705990467294431365554814539447127045693338367241000327801989743134706711978615329905401698525973300713788138534850137056291317406521947791360 (-119652287069043637833/31250000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p36_7 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB1Span2Cap64p36_7_0

private theorem support_Hlawka330_advB1Span2Cap64p36_7 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p36_7.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p36_7_0_valid : leaf_Hlawka330_advB1Span2Cap64p36_7_0.Valid model_Hlawka330_advB1Span2Cap64p36_7 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p36_7) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB1Span2Cap64p36_7_0 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p36_7 : tree_Hlawka330_advB1Span2Cap64p36_7.Valid model_Hlawka330_advB1Span2Cap64p36_7 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB1Span2Cap64p36_7_0_valid

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p36_7 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,false,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p36_7.orders model_Hlawka330_advB1Span2Cap64p36_7.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p36_7,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p36_7.orders model_Hlawka330_advB1Span2Cap64p36_7.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p36_7.orders model_Hlawka330_advB1Span2Cap64p36_7.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p36_7.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB1Span2Cap64p36_7.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p36_7.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p36_7,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p36_7.signs i (model_Hlawka330_advB1Span2Cap64p36_7.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p36_7 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p36_7,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p36_7 valid_Hlawka330_advB1Span2Cap64p36_7

private def model_Hlawka330_advB1Span2Cap64p36_8 : ChartReplay 128 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p36_8_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 2239336504734263205776901469686075170299315226288724139746146312592111557250769274109543207652327881612373990560549610475907947740664436574728547512180489784895347758303459949137637195440811901879969472814346442106562121900969440151336869952561152 (-262434804808317649911/62500000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p36_8 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB1Span2Cap64p36_8_0

private theorem support_Hlawka330_advB1Span2Cap64p36_8 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p36_8.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p36_8_0_valid : leaf_Hlawka330_advB1Span2Cap64p36_8_0.Valid model_Hlawka330_advB1Span2Cap64p36_8 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p36_8) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB1Span2Cap64p36_8_0 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p36_8 : tree_Hlawka330_advB1Span2Cap64p36_8.Valid model_Hlawka330_advB1Span2Cap64p36_8 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB1Span2Cap64p36_8_0_valid

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p36_8 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p36_8.orders model_Hlawka330_advB1Span2Cap64p36_8.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p36_8,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p36_8.orders model_Hlawka330_advB1Span2Cap64p36_8.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p36_8.orders model_Hlawka330_advB1Span2Cap64p36_8.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p36_8.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB1Span2Cap64p36_8.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p36_8.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p36_8,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p36_8.signs i (model_Hlawka330_advB1Span2Cap64p36_8.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p36_8 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p36_8,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p36_8 valid_Hlawka330_advB1Span2Cap64p36_8

private def model_Hlawka330_advB1Span2Cap64p36_9 : ChartReplay 128 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p36_9_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 13 29433768690433264233522396591316572639626324757062525761072312151166096265075113329797430999694671893106618306676965861126318692918483492365420026958886369637111094602434281296307748889961539282866176 (-62139716337916137/15625000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p36_9 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB1Span2Cap64p36_9_0

private theorem support_Hlawka330_advB1Span2Cap64p36_9 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p36_9.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p36_9_0_valid : leaf_Hlawka330_advB1Span2Cap64p36_9_0.Valid model_Hlawka330_advB1Span2Cap64p36_9 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p36_9) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB1Span2Cap64p36_9_0 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p36_9 : tree_Hlawka330_advB1Span2Cap64p36_9.Valid model_Hlawka330_advB1Span2Cap64p36_9 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB1Span2Cap64p36_9_0_valid

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p36_9 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p36_9.orders model_Hlawka330_advB1Span2Cap64p36_9.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p36_9,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p36_9.orders model_Hlawka330_advB1Span2Cap64p36_9.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p36_9.orders model_Hlawka330_advB1Span2Cap64p36_9.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p36_9.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB1Span2Cap64p36_9.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p36_9.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p36_9,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p36_9.signs i (model_Hlawka330_advB1Span2Cap64p36_9.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p36_9 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p36_9,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p36_9 valid_Hlawka330_advB1Span2Cap64p36_9

private def model_Hlawka330_advB1Span2Cap64p36_10 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 2084460136757966764569401837970528780885953559207356 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p36_10_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 12 552166001553064066363094367507241199087328445974454644146138790763102140487147751272414259983298569957470356880639502512349268205538462792177452872173955721448120329389482773437362176 (-129396978117943629/31250000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p36_10 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB1Span2Cap64p36_10_0

private theorem support_Hlawka330_advB1Span2Cap64p36_10 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p36_10.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p36_10_0_valid : leaf_Hlawka330_advB1Span2Cap64p36_10_0.Valid model_Hlawka330_advB1Span2Cap64p36_10 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p36_10) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB1Span2Cap64p36_10_0 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p36_10 : tree_Hlawka330_advB1Span2Cap64p36_10.Valid model_Hlawka330_advB1Span2Cap64p36_10 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB1Span2Cap64p36_10_0_valid

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p36_10 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p36_10.orders model_Hlawka330_advB1Span2Cap64p36_10.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p36_10,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p36_10.orders model_Hlawka330_advB1Span2Cap64p36_10.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p36_10.orders model_Hlawka330_advB1Span2Cap64p36_10.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p36_10.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB1Span2Cap64p36_10.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p36_10.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p36_10,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p36_10.signs i (model_Hlawka330_advB1Span2Cap64p36_10.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p36_10 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p36_10,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p36_10 valid_Hlawka330_advB1Span2Cap64p36_10

private def model_Hlawka330_advB1Span2Cap64p36_11 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 2240295851676954478019221576524066970048707376977584 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p36_11_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 742035656690984538120833419448358021180092895877176803172003323824156647330816038243906178038851585238925922741820466639430511555802177723850454331623236877084188687057189214102334879282075321101870961903902991279318076769019322402 (-1924505940570173732241/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p36_11 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB1Span2Cap64p36_11_0

private theorem support_Hlawka330_advB1Span2Cap64p36_11 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p36_11.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p36_11_0_valid : leaf_Hlawka330_advB1Span2Cap64p36_11_0.Valid model_Hlawka330_advB1Span2Cap64p36_11 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p36_11) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB1Span2Cap64p36_11_0 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p36_11 : tree_Hlawka330_advB1Span2Cap64p36_11.Valid model_Hlawka330_advB1Span2Cap64p36_11 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB1Span2Cap64p36_11_0_valid

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p36_11 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p36_11.orders model_Hlawka330_advB1Span2Cap64p36_11.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p36_11,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p36_11.orders model_Hlawka330_advB1Span2Cap64p36_11.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p36_11.orders model_Hlawka330_advB1Span2Cap64p36_11.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p36_11.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB1Span2Cap64p36_11.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p36_11.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p36_11,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p36_11.signs i (model_Hlawka330_advB1Span2Cap64p36_11.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p36_11 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p36_11,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p36_11 valid_Hlawka330_advB1Span2Cap64p36_11

private def model_Hlawka330_advB1Span2Cap64p36_12 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 2240295851676954478019221576524066970048707376977584 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p36_12_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 16 3452594311464608707243459247819312695692704230863417894184779416167657965899035404666289440120219971607205568645508881991250504203908468761525931162382356991814532364456902380231879389754397130130651351469005335018598968875458028639712961784500258 (-994146201316042547829/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p36_12 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB1Span2Cap64p36_12_0

private theorem support_Hlawka330_advB1Span2Cap64p36_12 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p36_12.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p36_12_0_valid : leaf_Hlawka330_advB1Span2Cap64p36_12_0.Valid model_Hlawka330_advB1Span2Cap64p36_12 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p36_12) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB1Span2Cap64p36_12_0 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p36_12 : tree_Hlawka330_advB1Span2Cap64p36_12.Valid model_Hlawka330_advB1Span2Cap64p36_12 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB1Span2Cap64p36_12_0_valid

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p36_12 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p36_12.orders model_Hlawka330_advB1Span2Cap64p36_12.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p36_12,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p36_12.orders model_Hlawka330_advB1Span2Cap64p36_12.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p36_12.orders model_Hlawka330_advB1Span2Cap64p36_12.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p36_12.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB1Span2Cap64p36_12.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p36_12.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p36_12,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p36_12.signs i (model_Hlawka330_advB1Span2Cap64p36_12.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p36_12 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p36_12,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p36_12 valid_Hlawka330_advB1Span2Cap64p36_12

private def model_Hlawka330_advB1Span2Cap64p36_13 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 3571492071678669738985286839993206633729192142594928 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p36_13_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 14 142566390576783980845595991031548250915175091718928877173213090187568783931459007951532442568808734530580267238268783357613138994019794671570676643297667468350523875943308271247855538919182657604200565822882964131840 (-2088659815246881162783/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p36_13 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB1Span2Cap64p36_13_0

private theorem support_Hlawka330_advB1Span2Cap64p36_13 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p36_13.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p36_13_0_valid : leaf_Hlawka330_advB1Span2Cap64p36_13_0.Valid model_Hlawka330_advB1Span2Cap64p36_13 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p36_13) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB1Span2Cap64p36_13_0 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p36_13 : tree_Hlawka330_advB1Span2Cap64p36_13.Valid model_Hlawka330_advB1Span2Cap64p36_13 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB1Span2Cap64p36_13_0_valid

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p36_13 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p36_13.orders model_Hlawka330_advB1Span2Cap64p36_13.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p36_13,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p36_13.orders model_Hlawka330_advB1Span2Cap64p36_13.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p36_13.orders model_Hlawka330_advB1Span2Cap64p36_13.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p36_13.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB1Span2Cap64p36_13.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p36_13.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p36_13,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p36_13.signs i (model_Hlawka330_advB1Span2Cap64p36_13.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p36_13 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p36_13,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p36_13 valid_Hlawka330_advB1Span2Cap64p36_13

private def model_Hlawka330_advB1Span2Cap64p36_14 : ChartReplay 128 5 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 400045710494474094832014130335228389766952276326136390728491051413893186440361698127176210418291178264178249731656712715817462596 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p36_14_0 : ReplayLeaf 5 0 := (decodeReplayLeaf 16 2492543126595450916295195135782962837123391299595677972214756714611653232738763564139081224001875446886364374641161834640050219962729575619424097418422807581520094943284632435038334255140910800241017491462658276459989455521990635474367133480669184 (-531957836927203054437/125000000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p36_14 : ChartTree 5 0 :=
  .leaf leaf_Hlawka330_advB1Span2Cap64p36_14_0

private theorem support_Hlawka330_advB1Span2Cap64p36_14 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p36_14.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p36_14_0_valid : leaf_Hlawka330_advB1Span2Cap64p36_14_0.Valid model_Hlawka330_advB1Span2Cap64p36_14 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p36_14) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB1Span2Cap64p36_14_0 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p36_14 : tree_Hlawka330_advB1Span2Cap64p36_14.Valid model_Hlawka330_advB1Span2Cap64p36_14 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB1Span2Cap64p36_14_0_valid

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p36_14 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p36_14.orders model_Hlawka330_advB1Span2Cap64p36_14.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p36_14,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p36_14.orders model_Hlawka330_advB1Span2Cap64p36_14.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p36_14.orders model_Hlawka330_advB1Span2Cap64p36_14.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p36_14.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB1Span2Cap64p36_14.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p36_14.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p36_14,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p36_14.signs i (model_Hlawka330_advB1Span2Cap64p36_14.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p36_14 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p36_14,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p36_14 valid_Hlawka330_advB1Span2Cap64p36_14

private def model_Hlawka330_advB1Span2Cap64p36_15 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 2240295851676954478019221576524066970048707376977584 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p36_15_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 739730801506021925431388279209388942558323578725699558175710276689733158508463639568071710416286325501384815104514283190082131580539988860527236909259572840241788803295027386836214967509897303989402336521933426186689926971518308386 (-4796320467906529779/1250000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p36_15 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB1Span2Cap64p36_15_0

private theorem support_Hlawka330_advB1Span2Cap64p36_15 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p36_15.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p36_15_0_valid : leaf_Hlawka330_advB1Span2Cap64p36_15_0.Valid model_Hlawka330_advB1Span2Cap64p36_15 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p36_15) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB1Span2Cap64p36_15_0 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p36_15 : tree_Hlawka330_advB1Span2Cap64p36_15.Valid model_Hlawka330_advB1Span2Cap64p36_15 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB1Span2Cap64p36_15_0_valid

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p36_15 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p36_15.orders model_Hlawka330_advB1Span2Cap64p36_15.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p36_15,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p36_15.orders model_Hlawka330_advB1Span2Cap64p36_15.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p36_15.orders model_Hlawka330_advB1Span2Cap64p36_15.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p36_15.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB1Span2Cap64p36_15.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p36_15.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p36_15,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p36_15.signs i (model_Hlawka330_advB1Span2Cap64p36_15.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p36_15 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p36_15,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p36_15 valid_Hlawka330_advB1Span2Cap64p36_15

private def model_Hlawka330_advB1Span2Cap64p36_16 : ChartReplay 128 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 68757013295427409424212578348233723165145146670080393958429300631144010789400 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p36_16_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 3231911893736252541858264160610454511631690978941396905285043736073338828497041591576717305754232777855024698493046663956112419637852820984429507139353462386071900243411323784261506827214312930973271619683753041759814706019246193750389809776070690 (-490947382304935349463/125000000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p36_16 : ChartTree 3 0 :=
  .leaf leaf_Hlawka330_advB1Span2Cap64p36_16_0

private theorem support_Hlawka330_advB1Span2Cap64p36_16 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p36_16.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p36_16_0_valid : leaf_Hlawka330_advB1Span2Cap64p36_16_0.Valid model_Hlawka330_advB1Span2Cap64p36_16 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p36_16) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB1Span2Cap64p36_16_0 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p36_16 : tree_Hlawka330_advB1Span2Cap64p36_16.Valid model_Hlawka330_advB1Span2Cap64p36_16 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB1Span2Cap64p36_16_0_valid

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p36_16 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p36_16.orders model_Hlawka330_advB1Span2Cap64p36_16.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p36_16,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p36_16.orders model_Hlawka330_advB1Span2Cap64p36_16.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p36_16.orders model_Hlawka330_advB1Span2Cap64p36_16.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p36_16.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB1Span2Cap64p36_16.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p36_16.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p36_16,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p36_16.signs i (model_Hlawka330_advB1Span2Cap64p36_16.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p36_16 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p36_16,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p36_16 valid_Hlawka330_advB1Span2Cap64p36_16

private def model_Hlawka330_advB1Span2Cap64p36_17 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 2204182577470411365666081809585499128086207331859052 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p36_17_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 16 3146539611901552183128909081733381390965191941522351221186017007365697851601747163268925549688797989703599746805178091453580482920602726488962435192633310898773650804891210396295288930522341948837168689920537815168136994871106743269836108031086626 (-25843724294422693449/6250000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p36_17 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB1Span2Cap64p36_17_0

private theorem support_Hlawka330_advB1Span2Cap64p36_17 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p36_17.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p36_17_0_valid : leaf_Hlawka330_advB1Span2Cap64p36_17_0.Valid model_Hlawka330_advB1Span2Cap64p36_17 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p36_17) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB1Span2Cap64p36_17_0 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p36_17 : tree_Hlawka330_advB1Span2Cap64p36_17.Valid model_Hlawka330_advB1Span2Cap64p36_17 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB1Span2Cap64p36_17_0_valid

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p36_17 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p36_17.orders model_Hlawka330_advB1Span2Cap64p36_17.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p36_17,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p36_17.orders model_Hlawka330_advB1Span2Cap64p36_17.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p36_17.orders model_Hlawka330_advB1Span2Cap64p36_17.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p36_17.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB1Span2Cap64p36_17.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p36_17.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p36_17,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p36_17.signs i (model_Hlawka330_advB1Span2Cap64p36_17.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p36_17 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p36_17,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p36_17 valid_Hlawka330_advB1Span2Cap64p36_17

private def model_Hlawka330_advB1Span2Cap64p36_18 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 3226466943479738080764052818222009289763638792157988 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p36_18_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 16 2910078379895040766118771076131841360386960242602181354109552816553085087685864808507378793570426170922688641004055273110710977908563267369218873179442179275163545507035636543614784783355591504266409090417396634578244432221414647404825525512048640 (-2140362751643383428783/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p36_18 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB1Span2Cap64p36_18_0

private theorem support_Hlawka330_advB1Span2Cap64p36_18 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p36_18.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p36_18_0_valid : leaf_Hlawka330_advB1Span2Cap64p36_18_0.Valid model_Hlawka330_advB1Span2Cap64p36_18 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p36_18) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB1Span2Cap64p36_18_0 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p36_18 : tree_Hlawka330_advB1Span2Cap64p36_18.Valid model_Hlawka330_advB1Span2Cap64p36_18 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB1Span2Cap64p36_18_0_valid

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p36_18 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p36_18.orders model_Hlawka330_advB1Span2Cap64p36_18.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p36_18,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p36_18.orders model_Hlawka330_advB1Span2Cap64p36_18.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p36_18.orders model_Hlawka330_advB1Span2Cap64p36_18.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p36_18.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB1Span2Cap64p36_18.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p36_18.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p36_18,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p36_18.signs i (model_Hlawka330_advB1Span2Cap64p36_18.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p36_18 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p36_18,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p36_18 valid_Hlawka330_advB1Span2Cap64p36_18

private def model_Hlawka330_advB1Span2Cap64p36_19 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 2192268035207235986884633082003063354230549200796268 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p36_19_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 823394412612639038639367540330740491545434167340712822930750019795065304885053018075839845343032575607645779657295645186251630766597994750379221514482686609574651254516155953548005661430138656947326669505066062556985138735181013026 (-1067756933565234292209/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p36_19 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB1Span2Cap64p36_19_0

private theorem support_Hlawka330_advB1Span2Cap64p36_19 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p36_19.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p36_19_0_valid : leaf_Hlawka330_advB1Span2Cap64p36_19_0.Valid model_Hlawka330_advB1Span2Cap64p36_19 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p36_19) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB1Span2Cap64p36_19_0 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p36_19 : tree_Hlawka330_advB1Span2Cap64p36_19.Valid model_Hlawka330_advB1Span2Cap64p36_19 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB1Span2Cap64p36_19_0_valid

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p36_19 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p36_19.orders model_Hlawka330_advB1Span2Cap64p36_19.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p36_19,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p36_19.orders model_Hlawka330_advB1Span2Cap64p36_19.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p36_19.orders model_Hlawka330_advB1Span2Cap64p36_19.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p36_19.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB1Span2Cap64p36_19.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p36_19.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p36_19,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p36_19.signs i (model_Hlawka330_advB1Span2Cap64p36_19.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p36_19 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p36_19,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p36_19 valid_Hlawka330_advB1Span2Cap64p36_19

private def model_Hlawka330_advB1Span2Cap64p36_20 : ChartReplay 128 1 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 15944967590564703977372268 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p36_20_0 : ReplayLeaf 1 0 := (decodeReplayLeaf 15 813059344961053368398794917433069349721533069715399138107649394639578772479212973151136371959488318106605797149859334563550617076570326577658620689510080306697075806672576668447354858943195688835322254208322275550595869546377822242 (-1054354671167132804289/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p36_20 : ChartTree 1 0 :=
  .leaf leaf_Hlawka330_advB1Span2Cap64p36_20_0

private theorem support_Hlawka330_advB1Span2Cap64p36_20 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p36_20.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p36_20_0_valid : leaf_Hlawka330_advB1Span2Cap64p36_20_0.Valid model_Hlawka330_advB1Span2Cap64p36_20 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p36_20) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB1Span2Cap64p36_20_0 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p36_20 : tree_Hlawka330_advB1Span2Cap64p36_20.Valid model_Hlawka330_advB1Span2Cap64p36_20 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB1Span2Cap64p36_20_0_valid

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p36_20 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p36_20.orders model_Hlawka330_advB1Span2Cap64p36_20.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p36_20,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p36_20.orders model_Hlawka330_advB1Span2Cap64p36_20.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p36_20.orders model_Hlawka330_advB1Span2Cap64p36_20.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p36_20.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB1Span2Cap64p36_20.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p36_20.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p36_20,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p36_20.signs i (model_Hlawka330_advB1Span2Cap64p36_20.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p36_20 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p36_20,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p36_20 valid_Hlawka330_advB1Span2Cap64p36_20

private def model_Hlawka330_advB1Span2Cap64p36_21 : ChartReplay 128 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 272957339081583788864046464296927113783390709546524893566421137329515827522948 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p36_21_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 3508428305191974272456675424368942592874938675087722395539427387146662930274087620575791608402958027561870664735059286854670975818413032660201699700245048673380300159351347418775944573360888805315600682033624231227058177824104903629106392775786530 (-2052845148928495413411/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p36_21 : ChartTree 3 0 :=
  .leaf leaf_Hlawka330_advB1Span2Cap64p36_21_0

private theorem support_Hlawka330_advB1Span2Cap64p36_21 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p36_21.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p36_21_0_valid : leaf_Hlawka330_advB1Span2Cap64p36_21_0.Valid model_Hlawka330_advB1Span2Cap64p36_21 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p36_21) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB1Span2Cap64p36_21_0 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p36_21 : tree_Hlawka330_advB1Span2Cap64p36_21.Valid model_Hlawka330_advB1Span2Cap64p36_21 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB1Span2Cap64p36_21_0_valid

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p36_21 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p36_21.orders model_Hlawka330_advB1Span2Cap64p36_21.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p36_21,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p36_21.orders model_Hlawka330_advB1Span2Cap64p36_21.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p36_21.orders model_Hlawka330_advB1Span2Cap64p36_21.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p36_21.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB1Span2Cap64p36_21.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p36_21.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p36_21,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p36_21.signs i (model_Hlawka330_advB1Span2Cap64p36_21.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p36_21 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p36_21,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p36_21 valid_Hlawka330_advB1Span2Cap64p36_21

private def model_Hlawka330_advB1Span2Cap64p36_22 : ChartReplay 128 5 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 2014758793243157410907934361462360397327145927038393865323329307691290668742730151300137870263327676224411759254506196309538558857 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p36_22_0 : ReplayLeaf 5 0 := (decodeReplayLeaf 16 2770248137670765610711702345058307652660750258163677162335786536649892441140318889410001660091051284673719108995028538530198478506886030614506082403932194142084748748456361577506356680288518050024817857112345465776647836379359124354524404229124096 (-105117736916015240973/25000000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p36_22 : ChartTree 5 0 :=
  .leaf leaf_Hlawka330_advB1Span2Cap64p36_22_0

private theorem support_Hlawka330_advB1Span2Cap64p36_22 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p36_22.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p36_22_0_valid : leaf_Hlawka330_advB1Span2Cap64p36_22_0.Valid model_Hlawka330_advB1Span2Cap64p36_22 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p36_22) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB1Span2Cap64p36_22_0 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p36_22 : tree_Hlawka330_advB1Span2Cap64p36_22.Valid model_Hlawka330_advB1Span2Cap64p36_22 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB1Span2Cap64p36_22_0_valid

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p36_22 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p36_22.orders model_Hlawka330_advB1Span2Cap64p36_22.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p36_22,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p36_22.orders model_Hlawka330_advB1Span2Cap64p36_22.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p36_22.orders model_Hlawka330_advB1Span2Cap64p36_22.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p36_22.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB1Span2Cap64p36_22.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p36_22.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p36_22,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p36_22.signs i (model_Hlawka330_advB1Span2Cap64p36_22.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p36_22 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p36_22,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p36_22 valid_Hlawka330_advB1Span2Cap64p36_22

private def model_Hlawka330_advB1Span2Cap64p36_23 : ChartReplay 128 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 12907956620291975943801392528649675187703099641303579510226913484735132674762541293077064026595114646124 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p36_23_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 15 785396600466546737821729894181490846090640358273368750422198097139290590441616467794584295761523367414839889143300820212784608863819763713124351233477312240106301374964781825964840953335871761806280348474574941506325150780054962210 (-2036964638571673220829/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p36_23 : ChartTree 4 0 :=
  .leaf leaf_Hlawka330_advB1Span2Cap64p36_23_0

private theorem support_Hlawka330_advB1Span2Cap64p36_23 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p36_23.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p36_23_0_valid : leaf_Hlawka330_advB1Span2Cap64p36_23_0.Valid model_Hlawka330_advB1Span2Cap64p36_23 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p36_23) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB1Span2Cap64p36_23_0 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p36_23 : tree_Hlawka330_advB1Span2Cap64p36_23.Valid model_Hlawka330_advB1Span2Cap64p36_23 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB1Span2Cap64p36_23_0_valid

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p36_23 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p36_23.orders model_Hlawka330_advB1Span2Cap64p36_23.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p36_23,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p36_23.orders model_Hlawka330_advB1Span2Cap64p36_23.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p36_23.orders model_Hlawka330_advB1Span2Cap64p36_23.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p36_23.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB1Span2Cap64p36_23.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p36_23.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p36_23,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p36_23.signs i (model_Hlawka330_advB1Span2Cap64p36_23.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p36_23 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p36_23,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p36_23 valid_Hlawka330_advB1Span2Cap64p36_23

private def model_Hlawka330_advB1Span2Cap64p36_24 : ChartReplay 128 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 12526203538556574357662990597735244600316311559015083360412602901571623054202421003266456084986343750252 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p36_24_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 15 767087363244229609194324471239286204266692039216860710341305219572816572650834746021196545661448418389718003804720682115679360280049828389049187787723726303171894663489121503892525692602632680853413096768858544066828973637875466274 (-994739386346841441/250000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p36_24 : ChartTree 4 0 :=
  .leaf leaf_Hlawka330_advB1Span2Cap64p36_24_0

private theorem support_Hlawka330_advB1Span2Cap64p36_24 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p36_24.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p36_24_0_valid : leaf_Hlawka330_advB1Span2Cap64p36_24_0.Valid model_Hlawka330_advB1Span2Cap64p36_24 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p36_24) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB1Span2Cap64p36_24_0 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p36_24 : tree_Hlawka330_advB1Span2Cap64p36_24.Valid model_Hlawka330_advB1Span2Cap64p36_24 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB1Span2Cap64p36_24_0_valid

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p36_24 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p36_24.orders model_Hlawka330_advB1Span2Cap64p36_24.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p36_24,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p36_24.orders model_Hlawka330_advB1Span2Cap64p36_24.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p36_24.orders model_Hlawka330_advB1Span2Cap64p36_24.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p36_24.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB1Span2Cap64p36_24.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p36_24.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p36_24,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p36_24.signs i (model_Hlawka330_advB1Span2Cap64p36_24.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p36_24 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p36_24,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p36_24 valid_Hlawka330_advB1Span2Cap64p36_24

private def model_Hlawka330_advB1Span2Cap64p36_25 : ChartReplay 128 1 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 15944967590564703977372268 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p36_25_0 : ReplayLeaf 1 0 := (decodeReplayLeaf 15 811759132425611662723340949838773307822548604130928495756631116088675086409914940090986780752250432907765855339020750047733439718471106781600927030239658861592878708470860359908847209468735113599592342320452904863169024929283739682 (-1052668598024656110387/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p36_25 : ChartTree 1 0 :=
  .leaf leaf_Hlawka330_advB1Span2Cap64p36_25_0

private theorem support_Hlawka330_advB1Span2Cap64p36_25 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p36_25.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p36_25_0_valid : leaf_Hlawka330_advB1Span2Cap64p36_25_0.Valid model_Hlawka330_advB1Span2Cap64p36_25 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p36_25) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB1Span2Cap64p36_25_0 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p36_25 : tree_Hlawka330_advB1Span2Cap64p36_25.Valid model_Hlawka330_advB1Span2Cap64p36_25 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB1Span2Cap64p36_25_0_valid

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p36_25 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p36_25.orders model_Hlawka330_advB1Span2Cap64p36_25.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p36_25,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p36_25.orders model_Hlawka330_advB1Span2Cap64p36_25.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p36_25.orders model_Hlawka330_advB1Span2Cap64p36_25.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p36_25.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB1Span2Cap64p36_25.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p36_25.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p36_25,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p36_25.signs i (model_Hlawka330_advB1Span2Cap64p36_25.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p36_25 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p36_25,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p36_25 valid_Hlawka330_advB1Span2Cap64p36_25

private def model_Hlawka330_advB1Span2Cap64p36_26 : ChartReplay 128 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 177064721110000522276861712172449748032171039263276661079830357051032898402924 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p36_26_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 15 676665568818228081802664684165601601475051095526298020148353170919177982647681305940798021945392536545780801666876763258708941832021177579727696884507653538028287989108429269292317319400558335683948702588132406260084883245004582912 (-13335123149126696997/3125000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p36_26 : ChartTree 3 0 :=
  .leaf leaf_Hlawka330_advB1Span2Cap64p36_26_0

private theorem support_Hlawka330_advB1Span2Cap64p36_26 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p36_26.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p36_26_0_valid : leaf_Hlawka330_advB1Span2Cap64p36_26_0.Valid model_Hlawka330_advB1Span2Cap64p36_26 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p36_26) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB1Span2Cap64p36_26_0 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p36_26 : tree_Hlawka330_advB1Span2Cap64p36_26.Valid model_Hlawka330_advB1Span2Cap64p36_26 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB1Span2Cap64p36_26_0_valid

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p36_26 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p36_26.orders model_Hlawka330_advB1Span2Cap64p36_26.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p36_26,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p36_26.orders model_Hlawka330_advB1Span2Cap64p36_26.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p36_26.orders model_Hlawka330_advB1Span2Cap64p36_26.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p36_26.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB1Span2Cap64p36_26.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p36_26.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p36_26,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p36_26.signs i (model_Hlawka330_advB1Span2Cap64p36_26.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p36_26 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p36_26,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p36_26 valid_Hlawka330_advB1Span2Cap64p36_26
private def cap_Hlawka330_advB1Span2Cap64p36_27_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4133853441633/5000000000000:ℚ),(10962581/50000000:ℚ),(40310071/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p36_27_2_valid : cap_Hlawka330_advB1Span2Cap64p36_27_2.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p36_27_2) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p36_27_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(22987139/100000000:ℚ),(354013/6250000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p36_27_3_valid : cap_Hlawka330_advB1Span2Cap64p36_27_3.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p36_27_3) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p36_27_6 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3620062366633/5000000000000:ℚ),(13825311/50000000:ℚ),(9632677/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p36_27_6_valid : cap_Hlawka330_advB1Span2Cap64p36_27_6.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p36_27_6) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(3814654702979/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(3814654702979/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p36_27_7 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2909255266633/5000000000000:ℚ),(24705397/50000000:ℚ),(17161367/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p36_27_7_valid : cap_Hlawka330_advB1Span2Cap64p36_27_7.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p36_27_7) (p:=(67/20:ℚ)) (caps:=![⟨(3814654702979/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(3814654702979/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB1Span2Cap64p36_27 : ChartReplay 128 129 9 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![true,true,true],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 1576324061487122603786855643272767450265230633283092326047908539141801549104673845783275530198807734419293570231734266049364477348581265520740104178022465736881758697720474377404592176146060675801545707183738797615835563184403522170605265025101318849842240096477948561832718086522317689096299648115795833735351762372845728861156579424805064917176482257709272168112845634808111552670680870417245847232028798317027351383247805074018285889681026947161891231792741914211106642586493237631192185995607407883901682936034307774866646724931501406006509457357711959023293277775051661090162414327875470901632173016817941180304843450596028602594682525340909662970207338047566997170647364725283149619696758348993905544977581334049902608294070443884851104155805585485817370066849904287131375565261990288786309553861355429540635230152778128587838273624151790055015575877849773511417371864830249667551013154456337569007024109491387988578964585359818734631613483180808717615657950745975756409976318995190700219500167491290477438445568099858231617070390127066418717389478834938000869059719446694517898512548637627519439344666775994985128828657729679116492264029026625173651936329307434799492352685674587521410186023430283675878915795907552822909843244302466536064704672429932196906329192616410432454052296204081819131667786597814338674114857372626652432050008787349726435118096989288608127156222947761184523142091011655870335999547232414690871792949610903346535835049962039178068525325829173334424359623307455960970254013022863919335553702044504486666707030790923741965797187578484203631826768786023727784060864497226892881145233518693627280485619028058305963235200418595729735396155823182413157947043049646740118403534977101374665220199556962495255691958957272295017695425788030118300990634969766367560205279350659439515894467013899264852268294173054910276579840855281888024926127028371312952256050804952596730191123845611340083765184103822377336496040000418570147471611095648869253097897993002943368997987653658463734093445312481787484675679037510945505423035690707983612000891198120910718349234426769671575134557201968083186557013330657481326220391592117594736335471318976829027149021031692852170177627179301757977339340210067055094688589419677181923916385048248123195890043706482638059567772744798535528864939013458892860065790042111633341871715030154603229965686845894532056083368313037194204473635404779656431110277958645219749564107786196900883694036724206870302182384442331180399712070375896977711187245839498113414844275734029998291757257702139189011615212246021879212576162870306431957625772350778420769044760358317124724536570501633450131952901753368309933087411197330509700136393819512094532719811620347260291294871581485034649986448144175695036656653617122804556504345814845139597780093567876283841559906885503939226124939609348175198270725796076629864692601189463314933775601803481473024550528267957855906784639785155022731662250082350028966846320345992141803942630690269670945841587155081035077308288679271544982023505907523035581760567023987059422508937449200388898636318708796312368538312470411499841914949994979809876183041577485829638797647136231746168265363891048556637254522045811358422926697749514557014413390087373866089995898810759515001262362898516174297648863038878843440210524348821235651871907466817111658027578840822709265573055 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p36_0_4,cap_Hlawka330_advB1Span2Cap64p36_0_2,cap_Hlawka330_advB1Span2Cap64p36_27_2,cap_Hlawka330_advB1Span2Cap64p36_27_3,cap_Hlawka330_advB1Span2Cap64p36_0_5,cap_Hlawka330_advB1Span2Cap64p36_0_3,cap_Hlawka330_advB1Span2Cap64p36_27_6,cap_Hlawka330_advB1Span2Cap64p36_27_7,cap_Hlawka330_advB1Span2Cap64p36_0_0]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p36_27_0 : ReplayLeaf 129 9 := (decodeReplayLeaf 13 5775552808901680729889531707643583833751288336478978485156646576358416627914234347665935890795366379100849817210541256799503128502221282038357607379168939566537192505924169664724057950162293933736192 (-3303581765933412321/781250000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p36_27_1 : ReplayLeaf 129 9 := (decodeReplayLeaf 16 3275936026448115914985893945593585023740739488949751020416632502355702926319823175641950118575605362821219141130079680385533767360359527337799183410584155940054508792793107266476923873412493494302546352769620525648805823401243222356119808968753408 (-530964026082869307/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p36_27_2 : ReplayLeaf 129 9 := (decodeReplayLeaf 16 2372582421316177243709407644817104891496202922862401200423193989792242364259468187800915526455106971662512552392075886196295279223118886701888809025238498363774573372040835364266979302801886013765956451517813218356552567128517816437164017619304704 (-33178505052152223189/7812500000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p36_27_3 : ReplayLeaf 129 9 := (decodeReplayLeaf 16 2121432256781178894820655996549795167956786446274529199634511766299304120197033141287103280178137700744778065649280337900323826024378769815541911212778910180736900695515359350265099790406859777559067664495564069817643108149508142319483008687382656 (-533823328407961729413/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p36_27_4 : ReplayLeaf 129 9 := (decodeReplayLeaf 16 216498083108715870711732084078578581094905487988741862587050686293035240691452760754725852184949959266568957972086990297453080747472043379474139825220587594717623531607903225332882645995672726793907388119246478475489503912773106147390033301352705 (-1073680516641621413409/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p36_27_5 : ReplayLeaf 129 9 := (decodeReplayLeaf 16 14626915503455102961764782640773424280633679774129123773192396153665271531099687927567030779790799907654600803038024335557582912014660203400759414251357518277240155803795692379044008008421615966936998147796300997463751186150762162238524525904129 (-423206063261571807003/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p36_27_6 : ReplayLeaf 129 9 := (decodeReplayLeaf 16 1332912070580531982109259845535779550431460614874739096346171606626068005861488612389835092257128843691055263787328085406175622192898301635948509077479389311558043477653221426877370841922952085136216061615815135580063104069561968401690606601855233 (-1067458450319389404891/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p36_27_7 : ReplayLeaf 129 9 := (decodeReplayLeaf 16 2105886796961243736184096828800285791850033959922377006169629754857621945995344324423969348642095752169949180245103815058975968869191563252436602734552095055401834501602061546189316201257804735858468254136736632004732069907577238674386181706744065 (-65877713799367518381/15625000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p36_27_8 : ReplayLeaf 129 9 := (decodeReplayLeaf 16 1297699041721503596920250592995932580996788303928353912756557492555418674806882548445014434434062417442427630950024785066633146952146520404206162997782160714856232541793514742741478597683079080928670041186703551357394989532672649367067149045416067 (-1044280724141778471/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p36_27_9 : ReplayLeaf 129 9 := (decodeReplayLeaf 16 609933413150406387604896476865346367486752677765013678481038327877232563407816534668092046363286270639878656998034605488118629167196618412229202046931882849842564055949693291357120550260947561005264669543058539386026190163234497083636920400298113 (-105132786915219198993/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p36_27_10 : ReplayLeaf 129 9 := (decodeReplayLeaf 16 617051648792162805507419716041472741329140202651959330528274644175489207958483045582231374201359691945049610578211331456564479155468453938320746093731608431201984284157924779982923366286813167033048273545761605870984968692097452758234750703468673 (-26472963620736008967/6250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p36_27_11 : ReplayLeaf 129 9 := (decodeReplayLeaf 16 2432499115255525116061765115485249786533365859086974701121902188212434652741644232983958557217362771760135829772462413057228966395069815278398799329986874762123897040978788553142813122067560631092000028889166957831257337444207577524984675553509637 (-17209882044365769069/4000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p36_27_12 : ReplayLeaf 129 9 := (decodeReplayLeaf 16 1952954479408849371522556313466151191594738213666727562105616819272842469082332766805702000926626516798567363918993235996406042206596533729672592693935541290827752639010074821387685548569920716823916451666334059316963567295889999328063821275726085 (-66014159022051267/15625000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p36_27_13 : ReplayLeaf 129 9 := (decodeReplayLeaf 16 929584767174595509885721491702272119833031289241519672741798167815584717440176651755173267276531038143180674913477267270676297727268062715908133592315444460454240975979382115160730830038818878073605270182915479087267191289163800529082974692565254 (-2148504769682678673483/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p36_27_14 : ReplayLeaf 129 9 := (decodeReplayLeaf 16 384666657358651629586241188321538658424471437619618684181154664626367276175312554158888561386072231950504866745319449951189184998782739959638518864428913729147779254030946376490998542366784135869370313005421282985668837793224462497791792321642759 (-2143061322472668118299/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p36_27_15 : ReplayLeaf 129 9 := (decodeReplayLeaf 16 952330953267962618086373651982990472053545721937794400278068238545720085410746027361578194055515864350679956268026072408267814443272546241714313616245739874242339008986404431818104534038847709002310845901813215928705306029032200482437504524878085 (-1699328442494361/400000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p36_27_16 : ReplayLeaf 129 9 := (decodeReplayLeaf 16 401147644812906415527497069761475556240125017539656175785924558174621768209532455206778679353978703667577538661002779810046410026194351951958830578106111599058611870820102282017256686410043971003690881946397343598542130367277112057237181726982405 (-526791551199214349391/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p36_27_17 : ReplayLeaf 129 9 := (decodeReplayLeaf 16 401147644812906415527497069761475556245261869006012009289089587357121640593152850461430307121563469493258001399794301212768916815048894557391923929943282789086398425831189205279628328656237814148422626844824707108290363796892537990978990428913925 (-1053583098042638769/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p36_27_18 : ReplayLeaf 129 9 := (decodeReplayLeaf 16 574365182288170309563540796234166008813351278828765764361846158679429072918806784408338213699879325628188847670851029880935615302065336426559031124198873787046164547756265554991494392281100263626761074806519197870149292758381874988215047419941128 (-1074490052849929527/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p36_27_19 : ReplayLeaf 129 9 := (decodeReplayLeaf 16 2918806680553024032361382264308461577975456050534565779655436866166892212006769400697334213212487878839229267292581601117907487599852255734251575623804478546038988322072007669352274399684752086449009761315500067551857200574075544726493983052136704 (-4253431372141539/1000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p36_27_20 : ReplayLeaf 129 9 := (decodeReplayLeaf 16 2419604113031865298596339982028311645899367326006266442816250601058303689388027893399461639664500836027322889797591346376847774716241942915147892541531897929587866921844113802471811044918459386591614870000466581571642095354400316951408762618618112 (-1049738806734543688737/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p36_27_21 : ReplayLeaf 129 9 := (decodeReplayLeaf 16 1467511541998458543294769794145796656690901310560903743299345809162050379609435666944812329619571663255307933440691593531298452345132440233252027497228583436945004293317451076753654133196374608639629030323456763304038314710533814929884183954837634 (-2097495626849131998381/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p36_27_22 : ReplayLeaf 129 9 := (decodeReplayLeaf 16 1775166460837680069782271297132238187283259221686920826922536301332801846354259516444791833902850865011360707091247240071396301704145784280236448373642902795527651238090757371758976587787703988244032361750175586734576657752617660795420996734025992 (-104455265681703957/25000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p36_27_23 : ReplayLeaf 129 9 := (decodeReplayLeaf 16 1690067854110972865129809221591263447643475649914200727682525076447913678868622009900775545654200603176479298948994236706187211424534541816439536876366525235766843734134763320121289982853205164076376452167572250865718462556119450298877827406901376 (-522801656092076139/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p36_27_24 : ReplayLeaf 129 9 := (decodeReplayLeaf 16 993039806507047075019344053873925947281826719523665748401839224616785158212430622181367884976443464935449995399663972195570007788436064471679610377408535560397776695166553000667220118794178198997823319505778455956953609049817967315991031928324353 (-26888710784669449491/6250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p36_27_25 : ReplayLeaf 129 9 := (decodeReplayLeaf 16 927251352827057794457317051060605937887082194524709842716116587271713772629198343158557960248436483159380447506256694201346713769917738110390826654935941550226010937198874962777261694074863573457337874910127803947974744077976071695794962857185541 (-2083305547657244760783/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p36_27_26 : ReplayLeaf 129 9 := (decodeReplayLeaf 16 910880049000837656345652182114653110346735473423234103471611599309382062469560621253727168406217504057151607426649997763539048775726918516175763438650729129606627642078243606808026528540685252753434940867263831587159169793204699476206268539470085 (-1055950478457297797079/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p36_27 : ChartTree 129 9 :=
  .split 1 true
    (.split 0 true
      (.split 0 false
        (.split 1 false
          (.leaf leaf_Hlawka330_advB1Span2Cap64p36_27_0)
          (.split 2 true
            (.split 2 false
              (.leaf leaf_Hlawka330_advB1Span2Cap64p36_27_1)
              (.leaf leaf_Hlawka330_advB1Span2Cap64p36_27_2))
            (.leaf leaf_Hlawka330_advB1Span2Cap64p36_27_3)))
        (.split 1 false
          (.split 2 true
            (.leaf leaf_Hlawka330_advB1Span2Cap64p36_27_4)
            (.leaf leaf_Hlawka330_advB1Span2Cap64p36_27_5))
          (.split 2 true
            (.split 2 false
              (.leaf leaf_Hlawka330_advB1Span2Cap64p36_27_6)
              (.leaf leaf_Hlawka330_advB1Span2Cap64p36_27_7))
            (.leaf leaf_Hlawka330_advB1Span2Cap64p36_27_8))))
      (.split 0 false
        (.split 1 false
          (.leaf leaf_Hlawka330_advB1Span2Cap64p36_27_9)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p36_27_10))
        (.split 2 true
          (.split 1 false
            (.split 2 false
              (.leaf leaf_Hlawka330_advB1Span2Cap64p36_27_11)
              (.leaf leaf_Hlawka330_advB1Span2Cap64p36_27_12))
            (.split 2 false
              (.split 0 false
                (.leaf leaf_Hlawka330_advB1Span2Cap64p36_27_13)
                (.leaf leaf_Hlawka330_advB1Span2Cap64p36_27_14))
              (.leaf leaf_Hlawka330_advB1Span2Cap64p36_27_15)))
          (.split 2 false
            (.leaf leaf_Hlawka330_advB1Span2Cap64p36_27_16)
            (.leaf leaf_Hlawka330_advB1Span2Cap64p36_27_17)))))
    (.split 0 false
      (.split 1 false
        (.leaf leaf_Hlawka330_advB1Span2Cap64p36_27_18)
        (.split 2 true
          (.split 0 true
            (.split 2 false
              (.leaf leaf_Hlawka330_advB1Span2Cap64p36_27_19)
              (.leaf leaf_Hlawka330_advB1Span2Cap64p36_27_20))
            (.leaf leaf_Hlawka330_advB1Span2Cap64p36_27_21))
          (.split 2 false
            (.leaf leaf_Hlawka330_advB1Span2Cap64p36_27_22)
            (.leaf leaf_Hlawka330_advB1Span2Cap64p36_27_23))))
      (.split 0 true
        (.leaf leaf_Hlawka330_advB1Span2Cap64p36_27_24)
        (.split 1 false
          (.leaf leaf_Hlawka330_advB1Span2Cap64p36_27_25)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p36_27_26))))

private theorem support_Hlawka330_advB1Span2Cap64p36_27 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p36_27.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p36_27_0_valid : leaf_Hlawka330_advB1Span2Cap64p36_27_0.Valid model_Hlawka330_advB1Span2Cap64p36_27 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p36_27) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p36_27_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p36_27_1_valid : leaf_Hlawka330_advB1Span2Cap64p36_27_1.Valid model_Hlawka330_advB1Span2Cap64p36_27 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p36_27) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 2 false false) leaf_Hlawka330_advB1Span2Cap64p36_27_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p36_27_2_valid : leaf_Hlawka330_advB1Span2Cap64p36_27_2.Valid model_Hlawka330_advB1Span2Cap64p36_27 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p36_27) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB1Span2Cap64p36_27_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p36_27_3_valid : leaf_Hlawka330_advB1Span2Cap64p36_27_3.Valid model_Hlawka330_advB1Span2Cap64p36_27 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p36_27) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p36_27_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p36_27_4_valid : leaf_Hlawka330_advB1Span2Cap64p36_27_4.Valid model_Hlawka330_advB1Span2Cap64p36_27 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p36_27) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 true false) leaf_Hlawka330_advB1Span2Cap64p36_27_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p36_27_5_valid : leaf_Hlawka330_advB1Span2Cap64p36_27_5.Valid model_Hlawka330_advB1Span2Cap64p36_27 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p36_27) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p36_27_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p36_27_6_valid : leaf_Hlawka330_advB1Span2Cap64p36_27_6.Valid model_Hlawka330_advB1Span2Cap64p36_27 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p36_27) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false) leaf_Hlawka330_advB1Span2Cap64p36_27_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p36_27_7_valid : leaf_Hlawka330_advB1Span2Cap64p36_27_7.Valid model_Hlawka330_advB1Span2Cap64p36_27 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p36_27) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB1Span2Cap64p36_27_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p36_27_8_valid : leaf_Hlawka330_advB1Span2Cap64p36_27_8.Valid model_Hlawka330_advB1Span2Cap64p36_27 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p36_27) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p36_27_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p36_27_9_valid : leaf_Hlawka330_advB1Span2Cap64p36_27_9.Valid model_Hlawka330_advB1Span2Cap64p36_27 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p36_27) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p36_27_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p36_27_10_valid : leaf_Hlawka330_advB1Span2Cap64p36_27_10.Valid model_Hlawka330_advB1Span2Cap64p36_27 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p36_27) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p36_27_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p36_27_11_valid : leaf_Hlawka330_advB1Span2Cap64p36_27_11.Valid model_Hlawka330_advB1Span2Cap64p36_27 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p36_27) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 2 false false) leaf_Hlawka330_advB1Span2Cap64p36_27_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p36_27_12_valid : leaf_Hlawka330_advB1Span2Cap64p36_27_12.Valid model_Hlawka330_advB1Span2Cap64p36_27 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p36_27) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_Hlawka330_advB1Span2Cap64p36_27_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p36_27_13_valid : leaf_Hlawka330_advB1Span2Cap64p36_27_13.Valid model_Hlawka330_advB1Span2Cap64p36_27 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p36_27) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p36_27_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p36_27_14_valid : leaf_Hlawka330_advB1Span2Cap64p36_27_14.Valid model_Hlawka330_advB1Span2Cap64p36_27 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p36_27) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p36_27_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p36_27_15_valid : leaf_Hlawka330_advB1Span2Cap64p36_27_15.Valid model_Hlawka330_advB1Span2Cap64p36_27 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p36_27) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 2 false true) leaf_Hlawka330_advB1Span2Cap64p36_27_15 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p36_27_16_valid : leaf_Hlawka330_advB1Span2Cap64p36_27_16.Valid model_Hlawka330_advB1Span2Cap64p36_27 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p36_27) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 true true).bisect 2 false false) leaf_Hlawka330_advB1Span2Cap64p36_27_16 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p36_27_17_valid : leaf_Hlawka330_advB1Span2Cap64p36_27_17.Valid model_Hlawka330_advB1Span2Cap64p36_27 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p36_27) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 true true).bisect 2 false true) leaf_Hlawka330_advB1Span2Cap64p36_27_17 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p36_27_18_valid : leaf_Hlawka330_advB1Span2Cap64p36_27_18.Valid model_Hlawka330_advB1Span2Cap64p36_27 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p36_27) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p36_27_18 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p36_27_19_valid : leaf_Hlawka330_advB1Span2Cap64p36_27_19.Valid model_Hlawka330_advB1Span2Cap64p36_27 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p36_27) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 2 false false) leaf_Hlawka330_advB1Span2Cap64p36_27_19 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p36_27_20_valid : leaf_Hlawka330_advB1Span2Cap64p36_27_20.Valid model_Hlawka330_advB1Span2Cap64p36_27 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p36_27) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 2 false true) leaf_Hlawka330_advB1Span2Cap64p36_27_20 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p36_27_21_valid : leaf_Hlawka330_advB1Span2Cap64p36_27_21.Valid model_Hlawka330_advB1Span2Cap64p36_27 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p36_27) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p36_27_21 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p36_27_22_valid : leaf_Hlawka330_advB1Span2Cap64p36_27_22.Valid model_Hlawka330_advB1Span2Cap64p36_27 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 1 false true).bisect 2 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p36_27) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 1 false true).bisect 2 true true).bisect 2 false false) leaf_Hlawka330_advB1Span2Cap64p36_27_22 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p36_27_23_valid : leaf_Hlawka330_advB1Span2Cap64p36_27_23.Valid model_Hlawka330_advB1Span2Cap64p36_27 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 1 false true).bisect 2 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p36_27) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 1 false true).bisect 2 true true).bisect 2 false true) leaf_Hlawka330_advB1Span2Cap64p36_27_23 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p36_27_24_valid : leaf_Hlawka330_advB1Span2Cap64p36_27_24.Valid model_Hlawka330_advB1Span2Cap64p36_27 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p36_27) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false) leaf_Hlawka330_advB1Span2Cap64p36_27_24 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p36_27_25_valid : leaf_Hlawka330_advB1Span2Cap64p36_27_25.Valid model_Hlawka330_advB1Span2Cap64p36_27 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p36_27) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true true).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p36_27_25 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p36_27_26_valid : leaf_Hlawka330_advB1Span2Cap64p36_27_26.Valid model_Hlawka330_advB1Span2Cap64p36_27 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p36_27) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true true).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p36_27_26 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p36_27 : tree_Hlawka330_advB1Span2Cap64p36_27.Valid model_Hlawka330_advB1Span2Cap64p36_27 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p36_27_0_valid,⟨⟨leaf_Hlawka330_advB1Span2Cap64p36_27_1_valid,leaf_Hlawka330_advB1Span2Cap64p36_27_2_valid⟩,leaf_Hlawka330_advB1Span2Cap64p36_27_3_valid⟩⟩,⟨⟨leaf_Hlawka330_advB1Span2Cap64p36_27_4_valid,leaf_Hlawka330_advB1Span2Cap64p36_27_5_valid⟩,⟨⟨leaf_Hlawka330_advB1Span2Cap64p36_27_6_valid,leaf_Hlawka330_advB1Span2Cap64p36_27_7_valid⟩,leaf_Hlawka330_advB1Span2Cap64p36_27_8_valid⟩⟩⟩,⟨⟨leaf_Hlawka330_advB1Span2Cap64p36_27_9_valid,leaf_Hlawka330_advB1Span2Cap64p36_27_10_valid⟩,⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p36_27_11_valid,leaf_Hlawka330_advB1Span2Cap64p36_27_12_valid⟩,⟨⟨leaf_Hlawka330_advB1Span2Cap64p36_27_13_valid,leaf_Hlawka330_advB1Span2Cap64p36_27_14_valid⟩,leaf_Hlawka330_advB1Span2Cap64p36_27_15_valid⟩⟩,⟨leaf_Hlawka330_advB1Span2Cap64p36_27_16_valid,leaf_Hlawka330_advB1Span2Cap64p36_27_17_valid⟩⟩⟩⟩,⟨⟨leaf_Hlawka330_advB1Span2Cap64p36_27_18_valid,⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p36_27_19_valid,leaf_Hlawka330_advB1Span2Cap64p36_27_20_valid⟩,leaf_Hlawka330_advB1Span2Cap64p36_27_21_valid⟩,⟨leaf_Hlawka330_advB1Span2Cap64p36_27_22_valid,leaf_Hlawka330_advB1Span2Cap64p36_27_23_valid⟩⟩⟩,⟨leaf_Hlawka330_advB1Span2Cap64p36_27_24_valid,⟨leaf_Hlawka330_advB1Span2Cap64p36_27_25_valid,leaf_Hlawka330_advB1Span2Cap64p36_27_26_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p36_27 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![true,true,true],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p36_27.orders model_Hlawka330_advB1Span2Cap64p36_27.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p36_27,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p36_27.orders model_Hlawka330_advB1Span2Cap64p36_27.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p36_27.orders model_Hlawka330_advB1Span2Cap64p36_27.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p36_27.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p36_0_4_valid
    · exact cap_Hlawka330_advB1Span2Cap64p36_0_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p36_27_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p36_27_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p36_0_5_valid
    · exact cap_Hlawka330_advB1Span2Cap64p36_0_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p36_27_6_valid
    · exact cap_Hlawka330_advB1Span2Cap64p36_27_7_valid
    · exact cap_Hlawka330_advB1Span2Cap64p36_0_0_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p36_27.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p36_27.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p36_27,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p36_27.signs i (model_Hlawka330_advB1Span2Cap64p36_27.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p36_27 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p36_27,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p36_27 valid_Hlawka330_advB1Span2Cap64p36_27
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (67/20 : ℝ)≤p) (hb : p≤(17/5 : ℝ))
    (i : Fin 28) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 28 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,2,1],![1,0,2]]]
    let S : Fin 28 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,false,true],![false,false,true]],![![true,true,true],![false,false,true],![true,false,false]],![![true,true,true],![false,false,true],![false,false,false]],![![true,true,true],![false,false,false],![false,true,true]],![![true,true,true],![false,false,false],![false,true,false]],![![true,true,true],![false,false,false],![false,false,true]],![![true,true,true],![false,false,false],![false,false,false]],![![true,true,true],![false,false,false],![false,true,true]],![![true,true,true],![false,false,false],![false,false,true]],![![true,true,true],![false,false,false],![false,true,false]],![![true,true,true],![false,false,false],![false,false,false]],![![true,true,true],![false,false,false],![true,false,true]],![![true,true,true],![false,false,false],![true,false,false]],![![true,true,true],![false,false,false],![false,false,true]],![![true,true,true],![false,false,false],![false,false,false]],![![true,true,true],![false,false,false],![true,false,true]],![![true,true,true],![false,false,false],![false,false,true]],![![true,true,true],![false,false,false],![true,false,false]],![![true,true,true],![false,false,false],![false,false,false]],![![true,true,true],![false,false,false],![true,true,false]],![![true,true,true],![false,false,false],![true,false,false]],![![true,true,true],![false,false,false],![false,true,false]],![![true,true,true],![false,false,false],![false,false,false]],![![true,true,true],![false,false,false],![true,true,false]],![![true,true,true],![false,false,false],![false,true,false]],![![true,true,true],![false,false,false],![true,false,false]],![![true,true,true],![false,false,false],![false,false,false]],![![true,true,true],![true,true,true],![true,true,true]]]
    OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p36_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p36_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p36_2 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p36_3 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p36_4 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p36_5 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p36_6 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p36_7 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p36_8 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p36_9 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p36_10 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p36_11 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p36_12 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p36_13 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p36_14 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p36_15 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p36_16 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p36_17 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p36_18 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p36_19 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p36_20 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p36_21 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p36_22 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p36_23 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p36_24 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p36_25 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p36_26 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p36_27 p ha hb X h

#print axioms solution
