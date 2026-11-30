-- Prove2me | solution 1 for Hlawka330.advB1Span2Cap64p59
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:50:04.747955+00:00
-- url     : https://prove2.me/submissions/b1f112ea-1e46-4b69-927c-b49215d74230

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
private def cap_Hlawka330_advB1Span2Cap64p59_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(354013/6250000:ℚ),(354013/6250000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p59_0_0_valid : cap_Hlawka330_advB1Span2Cap64p59_0_0.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p59_0_0) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p59_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(354013/6250000:ℚ),(22987139/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p59_0_1_valid : cap_Hlawka330_advB1Span2Cap64p59_0_1.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p59_0_1) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p59_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(64591459901/78125000000:ℚ),(83119/1562500:ℚ),(40310071/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p59_0_2_valid : cap_Hlawka330_advB1Span2Cap64p59_0_2.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p59_0_2) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p59_0_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(64591459901/78125000000:ℚ),(40310071/100000000:ℚ),(83119/1562500:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p59_0_3_valid : cap_Hlawka330_advB1Span2Cap64p59_0_3.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p59_0_3) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p59_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3348060216633/5000000000000:ℚ),(9632677/25000000:ℚ),(9632677/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p59_0_4_valid : cap_Hlawka330_advB1Span2Cap64p59_0_4.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p59_0_4) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p59_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3620062366633/5000000000000:ℚ),(13825311/50000000:ℚ),(9632677/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p59_0_5_valid : cap_Hlawka330_advB1Span2Cap64p59_0_5.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p59_0_5) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(3814654702979/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(3814654702979/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p59_0_6 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2909255266633/5000000000000:ℚ),(24705397/50000000:ℚ),(17161367/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p59_0_6_valid : cap_Hlawka330_advB1Span2Cap64p59_0_6.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p59_0_6) (p:=(67/20:ℚ)) (caps:=![⟨(3814654702979/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(3814654702979/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p59_0_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3620062366633/5000000000000:ℚ),(9632677/25000000:ℚ),(13825311/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p59_0_7_valid : cap_Hlawka330_advB1Span2Cap64p59_0_7.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p59_0_7) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(3814654702979/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3814654702979/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p59_0_8 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2909255266633/5000000000000:ℚ),(17161367/50000000:ℚ),(24705397/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p59_0_8_valid : cap_Hlawka330_advB1Span2Cap64p59_0_8.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p59_0_8) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(3814654702979/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3814654702979/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB1Span2Cap64p59_0 : ChartReplay 128 61 9 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,true,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 8509133571270339792577094087659834061664031933595356615141298628049991278634387895766289743463590391331855959099308571615727492512588537904435103069914051017986561220002813507827791450194348627165165303829479529169621829736824055005558140733865488288364219338538308709364279036685047062666917470298582068587791580455753333974407721143764068626983902557546262653412098713337270044152458044672402800953753570297485940436285796877495800567720747325792777593428796846940604603903371641286447918161440140315852243823227976802240145320745727955704514735852183204583159900249688444899594875644335885346042005539571513826457397735880011716173347857048810450963157640939250459309451278675234961118155574387645717419633060832823859362797131862679103858287874847992511947088882476228250634802932887058916440480322974282320425959932565961201859071158598478989134182891104946365653392336318740957717341967872083044480961619129810175305265935668198557903903227223517921905556914751528324112007821497857894859491569420109745844446913618647587448684669752776579558411631634630976259864304652746712503014326800018154926003419151020301004080348385672324419190952710295853441425583514106109775897567628504832042232364824352263969055336132632282091278238242857052560437902597644025041455770071010362073503401440595803385192205033694535948355376660048172192857535398701129358413898956786359774683934027611918756962053334073282738731356506655774537215469071613164278470824909952656961998421569960449233998788487025027557068785793816998228360210618419499022166569326710221127961397888461735159157105089 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p59_0_0,cap_Hlawka330_advB1Span2Cap64p59_0_1,cap_Hlawka330_advB1Span2Cap64p59_0_2,cap_Hlawka330_advB1Span2Cap64p59_0_3,cap_Hlawka330_advB1Span2Cap64p59_0_4,cap_Hlawka330_advB1Span2Cap64p59_0_5,cap_Hlawka330_advB1Span2Cap64p59_0_6,cap_Hlawka330_advB1Span2Cap64p59_0_7,cap_Hlawka330_advB1Span2Cap64p59_0_8]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p59_0_0 : ReplayLeaf 61 9 := (decodeReplayLeaf 16 3502313397346915969400796082351380003604043064649642443809506642812853560201347907257690947381655124537778497114971827467583825866062180421000462476894004021744553057259086098452593447637080277546723614336004429171244106894217600997341516059935232 (-2081472728562878857227/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p59_0_1 : ReplayLeaf 61 9 := (decodeReplayLeaf 16 3609749591954457210096864610689972424256456793115007847444156581246394185156566728624414354478551592839067801473411079006706649549884053473934548596148447760206580550800397465619530258615717887351945418006725343053532826415195030102259887487410309 (-1039397790263163879/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p59_0_2 : ReplayLeaf 61 9 := (decodeReplayLeaf 16 2832503715813240422834252103658801621756358301074874984970467864079099365323399839171136991510845607684430700226815512208180072360535546492641255048875037084311677940621395372981261216209940359543358507241584731859596095444996934427535673608470661 (-84570094032894505983/20000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p59_0_3 : ReplayLeaf 61 9 := (decodeReplayLeaf 16 2226265451301416493499100679342132504407559059137980600126400792948278372359141631724847582172229156317875138852952979158721034439434573790906130047362877445230513315698274160610346595645739418879341920234734713671871170194279703012362606695264385 (-263240145809016349323/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p59_0_4 : ReplayLeaf 61 9 := (decodeReplayLeaf 16 2226788004838730695656893934440553001368695993808563010603256674639616399403061829695941214342498176683670643373360004598852279057690795564448055043340048050933164419627562893562552111624827280881480930263045926805295762148180999389331997994020993 (-210427603630016034621/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p59_0_5 : ReplayLeaf 61 9 := (decodeReplayLeaf 16 3631723877236423580796360150483062168823535599978393119545182673099616955878046177330929069232668855234172471684542243210687605388966165412411443714000506673562432581626418063741841216324479347343482369617308094695865245351511866711207738112319618 (-2091450219548732781363/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p59_0_6 : ReplayLeaf 61 9 := (decodeReplayLeaf 16 3657511693741508027420881414044284934846581537021469863769521493803929359688872988697634111798511810165611737594198886885646520874761820180819413160526190865827653629703053967946690592934468402125732832895225853587178119513267363742282315989061762 (-526575244151297703/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p59_0_7 : ReplayLeaf 61 9 := (decodeReplayLeaf 16 3653483692085420890245287124194702129253548202805763436288544086780332495379040575843000831988267118890819769868926990855962810151743700446930471281483682983867268252515750210188612606248099644738584607946002892943622657574165901475171958016819330 (-210398135860186539/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p59_0_8 : ReplayLeaf 61 9 := (decodeReplayLeaf 16 3439325014837040586886556611360407041527155146637313984850313235394178823089849085183198646026324824211513946804163459192434386403348028304658625836850900966183913529694896694501654904315208200919998294054331365607622252106405188439503978485817473 (-2126334816682788606459/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p59_0_9 : ReplayLeaf 61 9 := (decodeReplayLeaf 16 3661536986516731852389922398082549045263004852602478645116924473757297917563862777879625649309137082867507232186511237062848801328513671249344986797341329309899175555401923396674769859183325602858301743394077652242816234506477995275847019270750338 (-16473586575157491/3906250000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p59_0_10 : ReplayLeaf 61 9 := (decodeReplayLeaf 16 2243647870956815854252964682369123389960184849566066632394256171100096807701010669626338942609174542839663925306748906331540228282206680136696576359844634071666568793132249765014410788447114277609152286548957970957861799855683660133504773655363713 (-4152966635881539/976562500000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p59_0_11 : ReplayLeaf 61 9 := (decodeReplayLeaf 16 2221399624050610232674107823524153819119540897068469043149427316678793444459026571798686143509553095684994957193567734613211006913846325655109568614058053549242728361541491506941090967719337372099531031254497840135630181190660280574616207554556033 (-531310523060213697/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p59_0_12 : ReplayLeaf 61 9 := (decodeReplayLeaf 16 1420560593748394292986776651109610791533649161082342595548009756162489078116619139462970069928903472713754000326135694298353447182174759002878510137475742928445716132474659598588028170873787522113779779008603645535705600519220843136530054153941251 (-267148127864420029149/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p59_0_13 : ReplayLeaf 61 9 := (decodeReplayLeaf 16 2420711889023390531052644157425822198385619372548386043932807522707582003453056475015029062746593130400183520884498791348627926061558578510424871823003860712280454377468816878997919259075725486609334572404570250044398922672096876640942092874326146 (-4141293739433732343/976562500000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p59_0_14 : ReplayLeaf 61 9 := (decodeReplayLeaf 16 952473872780435789877440609808932227587288669455296952608123596093497141325108962489797239036068398164874407775273746789378042572354799944472332279453469346683820122701969678191710511665181372380770971318863493667627782700325042476655237040128129 (-13361611796964496353/3125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p59_0_15 : ReplayLeaf 61 9 := (decodeReplayLeaf 16 2495316056863068610447277106004867101686405705823149523361432759802713651278630095814141256375928728407489238806652694731919170976877495447196738800736848328356552140109343108176386522754118522576740826612782823232755310002182790041008450419339394 (-266117124605892970983/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p59_0_16 : ReplayLeaf 61 9 := (decodeReplayLeaf 16 1276466208388155396284233614933488480121798585660539741211736159120183984498708723137250971718951323891343835178138089043401064909440661115870650135539801383548540421757562266736198058469786257461304152952050526404570035757923937351349080675782916 (-532280388888941868171/125000000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p59_0 : ChartTree 61 9 :=
  .split 1 false
    (.split 2 false
      (.split 1 true
        (.leaf leaf_Hlawka330_advB1Span2Cap64p59_0_0)
        (.leaf leaf_Hlawka330_advB1Span2Cap64p59_0_1))
      (.split 2 true
        (.leaf leaf_Hlawka330_advB1Span2Cap64p59_0_2)
        (.split 1 true
          (.leaf leaf_Hlawka330_advB1Span2Cap64p59_0_3)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p59_0_4))))
    (.split 2 false
      (.split 1 true
        (.leaf leaf_Hlawka330_advB1Span2Cap64p59_0_5)
        (.split 2 true
          (.leaf leaf_Hlawka330_advB1Span2Cap64p59_0_6)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p59_0_7)))
      (.split 1 true
        (.leaf leaf_Hlawka330_advB1Span2Cap64p59_0_8)
        (.split 2 true
          (.leaf leaf_Hlawka330_advB1Span2Cap64p59_0_9)
          (.split 0 false
            (.split 0 true
              (.leaf leaf_Hlawka330_advB1Span2Cap64p59_0_10)
              (.leaf leaf_Hlawka330_advB1Span2Cap64p59_0_11))
            (.split 0 true
              (.split 2 false
                (.split 1 false
                  (.leaf leaf_Hlawka330_advB1Span2Cap64p59_0_12)
                  (.leaf leaf_Hlawka330_advB1Span2Cap64p59_0_13))
                (.leaf leaf_Hlawka330_advB1Span2Cap64p59_0_14))
              (.split 2 true
                (.leaf leaf_Hlawka330_advB1Span2Cap64p59_0_15)
                (.leaf leaf_Hlawka330_advB1Span2Cap64p59_0_16)))))))

private theorem support_Hlawka330_advB1Span2Cap64p59_0 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p59_0.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p59_0_0_valid : leaf_Hlawka330_advB1Span2Cap64p59_0_0.Valid model_Hlawka330_advB1Span2Cap64p59_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p59_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false) leaf_Hlawka330_advB1Span2Cap64p59_0_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p59_0_1_valid : leaf_Hlawka330_advB1Span2Cap64p59_0_1.Valid model_Hlawka330_advB1Span2Cap64p59_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p59_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p59_0_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p59_0_2_valid : leaf_Hlawka330_advB1Span2Cap64p59_0_2.Valid model_Hlawka330_advB1Span2Cap64p59_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p59_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false) leaf_Hlawka330_advB1Span2Cap64p59_0_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p59_0_3_valid : leaf_Hlawka330_advB1Span2Cap64p59_0_3.Valid model_Hlawka330_advB1Span2Cap64p59_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p59_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false) leaf_Hlawka330_advB1Span2Cap64p59_0_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p59_0_4_valid : leaf_Hlawka330_advB1Span2Cap64p59_0_4.Valid model_Hlawka330_advB1Span2Cap64p59_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p59_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p59_0_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p59_0_5_valid : leaf_Hlawka330_advB1Span2Cap64p59_0_5.Valid model_Hlawka330_advB1Span2Cap64p59_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p59_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false) leaf_Hlawka330_advB1Span2Cap64p59_0_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p59_0_6_valid : leaf_Hlawka330_advB1Span2Cap64p59_0_6.Valid model_Hlawka330_advB1Span2Cap64p59_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p59_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false) leaf_Hlawka330_advB1Span2Cap64p59_0_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p59_0_7_valid : leaf_Hlawka330_advB1Span2Cap64p59_0_7.Valid model_Hlawka330_advB1Span2Cap64p59_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p59_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p59_0_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p59_0_8_valid : leaf_Hlawka330_advB1Span2Cap64p59_0_8.Valid model_Hlawka330_advB1Span2Cap64p59_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p59_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false) leaf_Hlawka330_advB1Span2Cap64p59_0_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p59_0_9_valid : leaf_Hlawka330_advB1Span2Cap64p59_0_9.Valid model_Hlawka330_advB1Span2Cap64p59_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p59_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false) leaf_Hlawka330_advB1Span2Cap64p59_0_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p59_0_10_valid : leaf_Hlawka330_advB1Span2Cap64p59_0_10.Valid model_Hlawka330_advB1Span2Cap64p59_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p59_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 0 true false) leaf_Hlawka330_advB1Span2Cap64p59_0_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p59_0_11_valid : leaf_Hlawka330_advB1Span2Cap64p59_0_11.Valid model_Hlawka330_advB1Span2Cap64p59_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p59_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p59_0_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p59_0_12_valid : leaf_Hlawka330_advB1Span2Cap64p59_0_12.Valid model_Hlawka330_advB1Span2Cap64p59_0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p59_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true false).bisect 2 false false).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p59_0_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p59_0_13_valid : leaf_Hlawka330_advB1Span2Cap64p59_0_13.Valid model_Hlawka330_advB1Span2Cap64p59_0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p59_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true false).bisect 2 false false).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p59_0_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p59_0_14_valid : leaf_Hlawka330_advB1Span2Cap64p59_0_14.Valid model_Hlawka330_advB1Span2Cap64p59_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p59_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true false).bisect 2 false true) leaf_Hlawka330_advB1Span2Cap64p59_0_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p59_0_15_valid : leaf_Hlawka330_advB1Span2Cap64p59_0_15.Valid model_Hlawka330_advB1Span2Cap64p59_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p59_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 true false) leaf_Hlawka330_advB1Span2Cap64p59_0_15 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p59_0_16_valid : leaf_Hlawka330_advB1Span2Cap64p59_0_16.Valid model_Hlawka330_advB1Span2Cap64p59_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p59_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p59_0_16 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p59_0 : tree_Hlawka330_advB1Span2Cap64p59_0.Valid model_Hlawka330_advB1Span2Cap64p59_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p59_0_0_valid,leaf_Hlawka330_advB1Span2Cap64p59_0_1_valid⟩,⟨leaf_Hlawka330_advB1Span2Cap64p59_0_2_valid,⟨leaf_Hlawka330_advB1Span2Cap64p59_0_3_valid,leaf_Hlawka330_advB1Span2Cap64p59_0_4_valid⟩⟩⟩,⟨⟨leaf_Hlawka330_advB1Span2Cap64p59_0_5_valid,⟨leaf_Hlawka330_advB1Span2Cap64p59_0_6_valid,leaf_Hlawka330_advB1Span2Cap64p59_0_7_valid⟩⟩,⟨leaf_Hlawka330_advB1Span2Cap64p59_0_8_valid,⟨leaf_Hlawka330_advB1Span2Cap64p59_0_9_valid,⟨⟨leaf_Hlawka330_advB1Span2Cap64p59_0_10_valid,leaf_Hlawka330_advB1Span2Cap64p59_0_11_valid⟩,⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p59_0_12_valid,leaf_Hlawka330_advB1Span2Cap64p59_0_13_valid⟩,leaf_Hlawka330_advB1Span2Cap64p59_0_14_valid⟩,⟨leaf_Hlawka330_advB1Span2Cap64p59_0_15_valid,leaf_Hlawka330_advB1Span2Cap64p59_0_16_valid⟩⟩⟩⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p59_0 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,true,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p59_0.orders model_Hlawka330_advB1Span2Cap64p59_0.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p59_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p59_0.orders model_Hlawka330_advB1Span2Cap64p59_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p59_0.orders model_Hlawka330_advB1Span2Cap64p59_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p59_0.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p59_0_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p59_0_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p59_0_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p59_0_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p59_0_4_valid
    · exact cap_Hlawka330_advB1Span2Cap64p59_0_5_valid
    · exact cap_Hlawka330_advB1Span2Cap64p59_0_6_valid
    · exact cap_Hlawka330_advB1Span2Cap64p59_0_7_valid
    · exact cap_Hlawka330_advB1Span2Cap64p59_0_8_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p59_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p59_0.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p59_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p59_0.signs i (model_Hlawka330_advB1Span2Cap64p59_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p59_0 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p59_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p59_0 valid_Hlawka330_advB1Span2Cap64p59_0

private def model_Hlawka330_advB1Span2Cap64p59_1 : ChartReplay 128 6 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,true,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 140614460370316071798632012804248346885227943685539818473009410021629081476552324353501153499832671341738229904483690338449264551600745248190668009481988231 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p59_1_0 : ReplayLeaf 6 0 := (decodeReplayLeaf 16 3698623154398908935175851704232690278862254158894830018759980573659364360523589461063313836190323739256556930683247787946792391933252327608675017319296953751009278049522928326247053502782649008682800643553614792900278046922138380400439862108233762 (-266247046991631381/62500000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p59_1 : ChartTree 6 0 :=
  .leaf leaf_Hlawka330_advB1Span2Cap64p59_1_0

private theorem support_Hlawka330_advB1Span2Cap64p59_1 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p59_1.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p59_1_0_valid : leaf_Hlawka330_advB1Span2Cap64p59_1_0.Valid model_Hlawka330_advB1Span2Cap64p59_1 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p59_1) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB1Span2Cap64p59_1_0 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p59_1 : tree_Hlawka330_advB1Span2Cap64p59_1.Valid model_Hlawka330_advB1Span2Cap64p59_1 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB1Span2Cap64p59_1_0_valid

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p59_1 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,true,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p59_1.orders model_Hlawka330_advB1Span2Cap64p59_1.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p59_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p59_1.orders model_Hlawka330_advB1Span2Cap64p59_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p59_1.orders model_Hlawka330_advB1Span2Cap64p59_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p59_1.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB1Span2Cap64p59_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p59_1.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p59_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p59_1.signs i (model_Hlawka330_advB1Span2Cap64p59_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p59_1 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p59_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p59_1 valid_Hlawka330_advB1Span2Cap64p59_1

private def model_Hlawka330_advB1Span2Cap64p59_2 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,true,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 1518223854302734711266067627675969356922699684139184 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p59_2_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 724764601102014809751677707756863132535889304481657832548022592777810365854826626705802318126495395130810174620967357298707484313951716843642838268385976258139226446085801873462747236499153456348073723063072425646112576084639285282 (-14685254584417917/3906250000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p59_2 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB1Span2Cap64p59_2_0

private theorem support_Hlawka330_advB1Span2Cap64p59_2 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p59_2.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p59_2_0_valid : leaf_Hlawka330_advB1Span2Cap64p59_2_0.Valid model_Hlawka330_advB1Span2Cap64p59_2 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p59_2) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB1Span2Cap64p59_2_0 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p59_2 : tree_Hlawka330_advB1Span2Cap64p59_2.Valid model_Hlawka330_advB1Span2Cap64p59_2 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB1Span2Cap64p59_2_0_valid

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p59_2 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,true,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p59_2.orders model_Hlawka330_advB1Span2Cap64p59_2.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p59_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p59_2.orders model_Hlawka330_advB1Span2Cap64p59_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p59_2.orders model_Hlawka330_advB1Span2Cap64p59_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p59_2.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB1Span2Cap64p59_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p59_2.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p59_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p59_2.signs i (model_Hlawka330_advB1Span2Cap64p59_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p59_2 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p59_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p59_2 valid_Hlawka330_advB1Span2Cap64p59_2

private def model_Hlawka330_advB1Span2Cap64p59_3 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,true,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 1518223854302734711266067627675969356922699684139184 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p59_3_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 726536285343363633032639782530638934336005514832604209795249101893522073209131810840454107947106037615342399478476304263910414797297937033691136231432791622407629814488556010044891304382165473825282282801092597202584119685070077986 (-117769222392865413/31250000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p59_3 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB1Span2Cap64p59_3_0

private theorem support_Hlawka330_advB1Span2Cap64p59_3 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p59_3.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p59_3_0_valid : leaf_Hlawka330_advB1Span2Cap64p59_3_0.Valid model_Hlawka330_advB1Span2Cap64p59_3 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p59_3) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB1Span2Cap64p59_3_0 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p59_3 : tree_Hlawka330_advB1Span2Cap64p59_3.Valid model_Hlawka330_advB1Span2Cap64p59_3 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB1Span2Cap64p59_3_0_valid

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p59_3 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,true,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p59_3.orders model_Hlawka330_advB1Span2Cap64p59_3.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p59_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p59_3.orders model_Hlawka330_advB1Span2Cap64p59_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p59_3.orders model_Hlawka330_advB1Span2Cap64p59_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p59_3.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB1Span2Cap64p59_3.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p59_3.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p59_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p59_3.signs i (model_Hlawka330_advB1Span2Cap64p59_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p59_3 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p59_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p59_3 valid_Hlawka330_advB1Span2Cap64p59_3

private def model_Hlawka330_advB1Span2Cap64p59_4 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,true,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 1518223854302734711266067627675969356922699684139184 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p59_4_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 726160208015665689308235885230342885683277739152250331065337091945561398345665416756257524525816333775707765457947544404200818890445847075543070504394035076813964360394832250143885201737020955946878123953549655339944104890890977314 (-117708260872743699/31250000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p59_4 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB1Span2Cap64p59_4_0

private theorem support_Hlawka330_advB1Span2Cap64p59_4 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p59_4.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p59_4_0_valid : leaf_Hlawka330_advB1Span2Cap64p59_4_0.Valid model_Hlawka330_advB1Span2Cap64p59_4 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p59_4) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB1Span2Cap64p59_4_0 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p59_4 : tree_Hlawka330_advB1Span2Cap64p59_4.Valid model_Hlawka330_advB1Span2Cap64p59_4 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB1Span2Cap64p59_4_0_valid

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p59_4 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,true,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p59_4.orders model_Hlawka330_advB1Span2Cap64p59_4.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p59_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p59_4.orders model_Hlawka330_advB1Span2Cap64p59_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p59_4.orders model_Hlawka330_advB1Span2Cap64p59_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p59_4.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB1Span2Cap64p59_4.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p59_4.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p59_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p59_4.signs i (model_Hlawka330_advB1Span2Cap64p59_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p59_4 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p59_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p59_4 valid_Hlawka330_advB1Span2Cap64p59_4

private def model_Hlawka330_advB1Span2Cap64p59_5 : ChartReplay 128 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,true,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 244794610365967900049126413143566926695424057167709598450356914451273359970480 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p59_5_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 3323422134950280976907595949822166392499575716491393177173751964497316431959593973905542004321463528683912190938931672796087972888071239894609756006364707493489706681913178565273579337302037569891898232768968448287524523320382069382475603021660194 (-956952142685332017/250000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p59_5 : ChartTree 3 0 :=
  .leaf leaf_Hlawka330_advB1Span2Cap64p59_5_0

private theorem support_Hlawka330_advB1Span2Cap64p59_5 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p59_5.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p59_5_0_valid : leaf_Hlawka330_advB1Span2Cap64p59_5_0.Valid model_Hlawka330_advB1Span2Cap64p59_5 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p59_5) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB1Span2Cap64p59_5_0 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p59_5 : tree_Hlawka330_advB1Span2Cap64p59_5.Valid model_Hlawka330_advB1Span2Cap64p59_5 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB1Span2Cap64p59_5_0_valid

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p59_5 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,true,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p59_5.orders model_Hlawka330_advB1Span2Cap64p59_5.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p59_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p59_5.orders model_Hlawka330_advB1Span2Cap64p59_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p59_5.orders model_Hlawka330_advB1Span2Cap64p59_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p59_5.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB1Span2Cap64p59_5.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p59_5.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p59_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p59_5.signs i (model_Hlawka330_advB1Span2Cap64p59_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p59_5 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p59_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p59_5 valid_Hlawka330_advB1Span2Cap64p59_5
private def cap_Hlawka330_advB1Span2Cap64p59_6_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4133853441633/5000000000000:ℚ),(40310071/100000000:ℚ),(10962581/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p59_6_1_valid : cap_Hlawka330_advB1Span2Cap64p59_6_1.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p59_6_1) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p59_6_10 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(330708274253/400000000000:ℚ),(40310071/100000000:ℚ),(214443/20000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p59_6_10_valid : cap_Hlawka330_advB1Span2Cap64p59_6_10.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p59_6_10) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p59_6_11 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8064516272573/10000000000000:ℚ),(20063241/50000000:ℚ),(9567017/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p59_6_11_valid : cap_Hlawka330_advB1Span2Cap64p59_6_11.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p59_6_11) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB1Span2Cap64p59_6 : ChartReplay 128 182 12 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,true,true],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 30199915042557753556424792298273855848084814992312360475976067069404820206496496711848964603103873126056883173097397743679484179949866455843455278795254964805824823038178406122671597482675467451226830330686569821427941517624579015650121175721275803966457566026300668043984767319429787450980320764117962047571490783722295499733829616389149496160710593151752168070602449705809087605868710929956652389582326215348542990392632426239537007413568926352802796350308470599843562395159222476909967202604048221605957396555785595817541888880104218365121036809111778344099754355273706475398215610408663015430658068232892660935793966669657049639407335720901454904173858474080376196985657792572217125323516385130861297852459723219743455931201452773272131252168002054389743324835797206119350762753365836352278229763629888762620377307379720266357127753925396419094526606519144008613368454932992112774166046406862539095597562880544556232462730112475939032156455012487209685896885325942467418496799009724024484328221101275933014361072883449604592107077258201234967820990902246425588459225855369663591451366101658067115991884039788052152011601932374885123567935401230161128458393219896670502661996806778531882135371969026230989472308002903010248994105042490730541769265986625848849896730249723720548206299836120303452844267563416115407867791613725761207123734897418048657030885747807279684140348345993471090220658290481822872657693813078626305596472303795291833617399465860364862207057913187639549320642952416843135019043699738342975752763037961551556221820674934066113337081385596633397468090925737110848190905839682463306689916847584812190237677867596739240968685702428227486082165323630069726558103034843751279245857044279500938274938820574757458149477436292559330186058898033171446572020593612316680988975845087823827989301097445449637844171060121060660385397400190833544146226513140101973387118337827260124606313801350720302353369652095833758053684227570970309591128569722995809911290063709987630532043374549441287499365931902259809504453986211395116693102710804697259348812597343778244306025392756107119764426007800119776235152611536884147057230412912354210541729839029328558118114458882671502506294840492168177104788227975886430927571294749447566363523989944034141745636714356054630040153730217116102237670384983583141196320028537195591534677186893754716072273005636691483762236216215953783433111546234212905562592015314444306112044242737428262479447999175430140411300709503972382628492378403091536223475217062703341756644449299397743460804763583746878995462808099486910196563423673299481619228220035804429081153264886397552001048234822980598338935332430891256196548833569320743964747341565684550663511240903668360640241127278111388274258633002841800119105388579015309966752582202448126090648794776673238352828288854998014894187504515428113018415553546023766375307038881483757157376601963544175188038293100192325051820536058669654713425946906634852933751616097936153333024905399086857951608978489520304521660923952114890888083348829161649617588496551456452089356944285008753501490421875645648028781111866189844637731229997813428791293351952153656551609372795390549845223147402392729831862986233417397658364565962067046608777514283877829901743417366423395235432540887998950673926337444210056000311636721638136753373028284275036530362416177599172754537549234368980799021508517661357119963830191331309559995353492978181153310037610041332563549751368946405674583822239577876564484059864226688988354167373520361875664409181046901479666622914086962200905074939951973080767849241762624604891529823482907834680677839426724630514919317690614118197790035168356024194121332503125845499555369478093277539993126503358106725841368264431155823617170374654372724344024882915421704672744303375561195792559033453811875839559426229053629201223598587368598020982943429728840675057349154267184286153801575733644927866712319743367890595054114829765358931432259958963135192439650175341016743470728893274131453146572851256815715327052241498609647766735607277263667901393145897227673056775911336885398877339135786198337618451047716863754796575875361918263733693498507985628318742013942157337886242375599043081945092890149487531706766555843356755381755336161856119440934647082459795917397579394984103422870694894922129201213665405245658566439571003271624718514799375592670023854283997026712073494144959174260604774184647809667911798081217911555223807371271979154346197439861197942434270489270770189447280346452694001185277935319863649219383838935587488075046841420646544105667798224275354265452174494480751136312790291824434798363631235038716579465540767758315316244200416483892479553927447583687518273643328089634278305107214103838271528550554056692 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p59_0_1,cap_Hlawka330_advB1Span2Cap64p59_6_1,cap_Hlawka330_advB1Span2Cap64p59_0_3,cap_Hlawka330_advB1Span2Cap64p59_0_0,cap_Hlawka330_advB1Span2Cap64p59_0_4,cap_Hlawka330_advB1Span2Cap64p59_0_2,cap_Hlawka330_advB1Span2Cap64p59_0_5,cap_Hlawka330_advB1Span2Cap64p59_0_6,cap_Hlawka330_advB1Span2Cap64p59_0_7,cap_Hlawka330_advB1Span2Cap64p59_0_8,cap_Hlawka330_advB1Span2Cap64p59_6_10,cap_Hlawka330_advB1Span2Cap64p59_6_11]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p59_6_0 : ReplayLeaf 182 12 := (decodeReplayLeaf 16 3655048748004226532054520774498742688161395186952715492144313569923585851314938160199540874323112287581108146361764937753651167218581116174694690022294698573764952183080700964097269382901350338534815604415615324839043325769685267309771199411306625 (-1315551620473446417/312500000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p59_6_1 : ReplayLeaf 182 12 := (decodeReplayLeaf 16 3737319283109587723396922414935034797735180949935179445154088032400523036004895134569561101488051249128333410021976994002645182363083414773519918231610546851881705671398007351519247532282729073055333223926386107841634495163867457204799960239292545 (-1076130430333604130723/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p59_6_2 : ReplayLeaf 182 12 := (decodeReplayLeaf 16 2095412388164444161179571044562391362059385567723297343185515331032319147159845145781300385514993880574889168229794972520909057221437667053611063481722726731941772122141260335999457921446297612590725392405374461162718233021403680493767907879035009 (-2149110273631405053513/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p59_6_3 : ReplayLeaf 182 12 := (decodeReplayLeaf 16 2433904373250323656736722583764975879675189839404645619754741651408474176700515288538408375441235784401167250702071332779817632699377005191476461886634562659718295497680603688526574712882566985591701666154214797578237832008004085303069065751359617 (-423205409533522117911/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p59_6_4 : ReplayLeaf 182 12 := (decodeReplayLeaf 16 2245672342651273271578157422435773609605079821570636841439763459838952535446903387927944624660763980938890984669367269580977808334231891139453601422627281878341431180980506229899480644609915452803801489072048864028222746663972549437944634323099777 (-530550506394495260031/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p59_6_5 : ReplayLeaf 182 12 := (decodeReplayLeaf 16 2914406650576058550462955972205596623917447077401645332860208876595175162337862131083419012201844959358803963671961531608782913895068897214333003461811964407275730002269391819230060044324297456400597098967894319015065128397153338115825521465233537 (-2114403017658275765307/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p59_6_6 : ReplayLeaf 182 12 := (decodeReplayLeaf 16 2025924540914639075005665153642846397038591337345615976855839624996741816270754088036740966548049116510662978701953638249820594301491269573059282906968068861186816613161824426628156551833903635882196537205093397072389436358994766672496568149995649 (-1057658032539486765537/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p59_6_7 : ReplayLeaf 182 12 := (decodeReplayLeaf 16 2026967147483855147814835296799077111971917696038959298497337825974854289263018959571703264898033193639740323667948135164617259185377927662893862468146576000238816303957509064427786598576685045357440566167311516701676391965640875223502076582703233 (-2113751580546901256433/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p59_6_8 : ReplayLeaf 182 12 := (decodeReplayLeaf 16 1803035401112969960654927061390456263891931990153570983716264443287210195754291050128927872216290526511980853573700912974222280812676475093152644152495880172327770201219616537572842229848710902855135775399200302734539618788223303046192825300308226 (-2151161142883367527377/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p59_6_9 : ReplayLeaf 182 12 := (decodeReplayLeaf 16 1243291846801185551093026337272303226621461795364904218986566427491781320908422834309729064212305125680213600524447919781358821178456886942392099735484960335053272889984578399178899576564435792615140174849202544019223692329139675019633305241448706 (-533589670461782014041/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p59_6_10 : ReplayLeaf 182 12 := (decodeReplayLeaf 16 2541818867658766929519424563618110407206001408603486167707772627143904908698065275689052631790842187429719193211494855487263146098994784195267701117038745229354520875880575893292065975887982720252256079423445842382584696604822113898187426406649985 (-1057688518154142575949/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p59_6_11 : ReplayLeaf 182 12 := (decodeReplayLeaf 16 2534875667395873846573012966100849038400041292252589513297757114737061010075109083753904128202297778007260969176859707692581254115380099395940831476580171779661183029783829495422935241989082206981123389159417437389401399730797547145863499172282628 (-2102348645401319577219/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p59_6_12 : ReplayLeaf 182 12 := (decodeReplayLeaf 16 1597910711309229041405076716984010258047973890517234447352474773736711875183446133135691776214009694573165173372668602925955798722465513188590283634027146739272688926110559462160272101304339823752158244309127406597291269237020777099867324867035267 (-2087236677074818233/488281250000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p59_6_13 : ReplayLeaf 182 12 := (decodeReplayLeaf 16 2086188101839153397449325347213974756197953002862005393890646716112543844640374317854572768561282080750315469769499714880908630178352383326770104921562250841277480121644283378468466759951598945052164157253719511270071675377669803317216696773611651 (-66584371336263907869/15625000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p59_6_14 : ReplayLeaf 182 12 := (decodeReplayLeaf 16 1245390864813248005378548678916489782231392026515481489524986203891982058676482987862532283950056081023932032493220665303289195321580611436091657511397104119680373170670378705673357783481209774298067345039449323704249817811458011162203664038416642 (-33441077290583002791/7812500000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p59_6_15 : ReplayLeaf 182 12 := (decodeReplayLeaf 16 1502670914178847155300556055204363144600636173938238879453345010596101563411883325230701222721355603289940505510785487599193422630141971644645085536814562789665408466437497461924229441796157539526917904915300403939284623635349464126945797197259010 (-16790814230797769847/3906250000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p59_6_16 : ReplayLeaf 182 12 := (decodeReplayLeaf 16 2981406625175252915777197053896582774975010867268570280039952152580643298148195542181027649410937701534009885313999611878737618183754880041663892506769937678790064567937390643728286865105929674403129847632527576397959273163143138862598676886593665 (-13202167680702959001/3125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p59_6_17 : ReplayLeaf 182 12 := (decodeReplayLeaf 16 1541380665434636651554565431308460088596841721957567996027673679902624795113056167744820278252590029651004359222309788562533593805282630902733464835724229264907187219683104130290368234813980263218410148044237775765249174930667916830103401141944583 (-2144061897860862016257/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p59_6_18 : ReplayLeaf 182 12 := (decodeReplayLeaf 16 2538798361308397344555432667833401457365443513286350122794948435158287162631769762444247511710714042969999155533708341889643263174162957561505258826472940979931657224352711492054584258518561303836051757100137666297859595297511917568203292195938564 (-536821205789924156787/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p59_6_19 : ReplayLeaf 182 12 := (decodeReplayLeaf 16 2254050806973912693673905418094144241910800893194723407298044778793455209191388302423966934422584186340731862916943102799798647575032324411349580158770471368404888619815626998422062459902296089515300603216549886517343372772661055504641212977029249 (-1060727921372190915441/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p59_6_20 : ReplayLeaf 182 12 := (decodeReplayLeaf 16 1783579723860640865448701093236254822226123557170924600785101946293602862935765320091181656466465591325697632316622950884546125716481189196925453961460347302772706730252820763942969628422394585549867241751897394795146117883250505934682258285887751 (-8359451523885051297/1953125000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p59_6_21 : ReplayLeaf 182 12 := (decodeReplayLeaf 16 1404336923929226547997707477724307404216322195455879592189251113741051645554766721296190980285004769277274823437746726044535625568563878152487891089869236833145890865532460586680966118321520155893564995363043348251386381039027524268446451049410824 (-1076121577087765436001/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p59_6_22 : ReplayLeaf 182 12 := (decodeReplayLeaf 16 1704798123119557934642557466820885023931401456227715317325038999751310905883151910379335931684718624287541055336378881338697800672476093437202674380601556863340782399097490896258816058898622578596830911713862193721221624685768258309416419732197506 (-132958286334294925629/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p59_6_23 : ReplayLeaf 182 12 := (decodeReplayLeaf 16 1725968261489078373098054390470578535017483316643000241398917046839566710527256955479564173808602054128200145939285474780545745130081564690355589008511675449355993887711437358409737615133670731704735675894288303872131297403780642440074011166789763 (-2149931881912655959209/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p59_6_24 : ReplayLeaf 182 12 := (decodeReplayLeaf 16 1756070048909853919837858908435012843061673915631231765580947669137973787792735201150748994401818892289789290408846744748623158172513248615995350224268194629121410517499924609438773680609332399115975683673896735706620069517060635359639499836801282 (-535349106037002489723/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p59_6_25 : ReplayLeaf 182 12 := (decodeReplayLeaf 16 788476949013138987681997955839861437594830008214755059424753031550079102495977657530490454095339804410848647981881685544982119423533295726848991745079830176579782939834529834367626816945098809547018091681139195666811333901416488837167069990912258 (-1061118246515586470007/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p59_6_26 : ReplayLeaf 182 12 := (decodeReplayLeaf 16 2006755093391227278365310960266474851898414669116162828342709439787933440229947623290974106796496757564884061912892562471068367986949535335609256005003571703964686178333783526601828677537128799080207988992539871082439447245495928881074525914644611 (-1069553908188987293049/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p59_6_27 : ReplayLeaf 182 12 := (decodeReplayLeaf 16 1215533632031185087415354348079839994152217875006568295698626636421378641345451976057556322809815969702303375321718228205499639584197266942596457596905587524532811319882428942140068494335413521970655242395237506715888334606623560349303015188287755 (-429490444749085962363/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p59_6_28 : ReplayLeaf 182 12 := (decodeReplayLeaf 16 1173363363613250353390791688755299179545214156936847445722524236944454204471717896570684656417208333169132219929938733697046130052504562243234454609620617345723333924251744733430029572421500864575808756368763367427615812463636780258881728567775499 (-2142410315345868415833/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p59_6_29 : ReplayLeaf 182 12 := (decodeReplayLeaf 16 2819106190142496416860221440156358973469888657492790597976507711172438028661178166003364443780625708687281095409493666768620853263462125656880645359289547184830415344368899182514919107148439771324025753018441429094022822443199788600121507208302721 (-133672638132833846199/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p59_6_30 : ReplayLeaf 182 12 := (decodeReplayLeaf 16 841960962544611335498747649611952860487571337291223091191203933850026218379647842737411227910980840911094227211577450913236931195793201915795748467152530128281593952565858038271233688503411963639515698275848782340826818497133068084564530068717831 (-2150582098506276841653/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p59_6_31 : ReplayLeaf 182 12 := (decodeReplayLeaf 16 2666452288239606338370788080990650330481656891505333945873580654638977813545011679480029489842432250565397673828681683122258595606708953433997117134830798853780668431358740279935999075179823237224457044545696091027481682268308976533391296031412484 (-1068454098266473450413/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p59_6_32 : ReplayLeaf 182 12 := (decodeReplayLeaf 16 982869391446366173469419373747674992153790807860353321592454981531797368741655888573218447139855590763688727370641454320607218435751124011136584518948267401505816839334809928225531009942682985320759345029504205673591604410572692323524127976276232 (-133314631975135542531/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p59_6_33 : ReplayLeaf 182 12 := (decodeReplayLeaf 16 857376864927871360716755309480179220022017936098239313787214353285095444908748197268731506556260138863353590667866573016253134963100104221192868517022334001316715689610338085220729297521152118580088822642644197370702307196405117874086269010346114 (-528326321779487179827/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p59_6_34 : ReplayLeaf 182 12 := (decodeReplayLeaf 16 1957892873410475754160108884042092238598448099864868733006953433253747416609138953167823638782085961899600533756540657584975863023439722314137354241157354611919816387307273317576834214164775508263791290283925873025490956662415050928655493583339780 (-42871451525752593/10000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p59_6_35 : ReplayLeaf 182 12 := (decodeReplayLeaf 16 1312168763275509503379920582747169960226003613243539489092350338257713788531272295837483865609942055180236667353737422351986794782587136715123060829850986154719266169143717160373421377317292048229617901887661106102220737418979680110707342918148360 (-67083363318649739673/15625000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p59_6_36 : ReplayLeaf 182 12 := (decodeReplayLeaf 16 994762706830005043093527881549263378358812554888908640780735110379749150937515682438706513616974042785302351420227061519114487577587184278394343477516821289424073426624876150090170477667118989528593700671392257066868804553469400979913054423560457 (-1063435584862651256331/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p59_6_37 : ReplayLeaf 182 12 := (decodeReplayLeaf 16 1828302044568103179669379859818094139316081700654500587443618403752742029503358516534390368357740971957478323969277992550922838189593847328448561626131648077097056643263573415559244366877980894121473390820636685146428119160007220767100313316884740 (-268484830575000696279/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p59_6_38 : ReplayLeaf 182 12 := (decodeReplayLeaf 16 887406788864972822450238334712810635913577074502234639216215553082233784998382017893776816992716409346001228410166328923044122435594099291509127893760321306156623546348169075987653171177210519308459046727231780777688800251787598495308633293172866 (-1072638435105672597423/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p59_6_39 : ReplayLeaf 182 12 := (decodeReplayLeaf 16 467213159701967985870850245824716719913212593131859741704096094344746713387609356115391896368255193444361529794769466227653403553434569059160989648536926567057778095584134223119493989164033179311131918398016254103929702462937782990211578222137474 (-211763186370065940171/50000000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p59_6 : ChartTree 182 12 :=
  .split 0 false
    (.split 2 false
      (.split 1 false
        (.leaf leaf_Hlawka330_advB1Span2Cap64p59_6_0)
        (.leaf leaf_Hlawka330_advB1Span2Cap64p59_6_1))
      (.split 2 true
        (.split 1 false
          (.leaf leaf_Hlawka330_advB1Span2Cap64p59_6_2)
          (.split 1 true
            (.leaf leaf_Hlawka330_advB1Span2Cap64p59_6_3)
            (.split 0 true
              (.leaf leaf_Hlawka330_advB1Span2Cap64p59_6_4)
              (.leaf leaf_Hlawka330_advB1Span2Cap64p59_6_5))))
        (.split 0 true
          (.leaf leaf_Hlawka330_advB1Span2Cap64p59_6_6)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p59_6_7))))
    (.split 2 false
      (.split 0 true
        (.split 2 true
          (.leaf leaf_Hlawka330_advB1Span2Cap64p59_6_8)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p59_6_9))
        (.split 2 true
          (.leaf leaf_Hlawka330_advB1Span2Cap64p59_6_10)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p59_6_11)))
      (.split 2 true
        (.split 0 true
          (.split 1 false
            (.leaf leaf_Hlawka330_advB1Span2Cap64p59_6_12)
            (.split 1 true
              (.leaf leaf_Hlawka330_advB1Span2Cap64p59_6_13)
              (.split 1 false
                (.leaf leaf_Hlawka330_advB1Span2Cap64p59_6_14)
                (.leaf leaf_Hlawka330_advB1Span2Cap64p59_6_15))))
          (.split 1 false
            (.split 1 true
              (.split 0 false
                (.leaf leaf_Hlawka330_advB1Span2Cap64p59_6_16)
                (.leaf leaf_Hlawka330_advB1Span2Cap64p59_6_17))
              (.leaf leaf_Hlawka330_advB1Span2Cap64p59_6_18))
            (.split 1 true
              (.split 0 false
                (.leaf leaf_Hlawka330_advB1Span2Cap64p59_6_19)
                (.leaf leaf_Hlawka330_advB1Span2Cap64p59_6_20))
              (.split 0 true
                (.leaf leaf_Hlawka330_advB1Span2Cap64p59_6_21)
                (.leaf leaf_Hlawka330_advB1Span2Cap64p59_6_22)))))
        (.split 0 true
          (.split 1 false
            (.leaf leaf_Hlawka330_advB1Span2Cap64p59_6_23)
            (.split 1 true
              (.split 2 true
                (.leaf leaf_Hlawka330_advB1Span2Cap64p59_6_24)
                (.leaf leaf_Hlawka330_advB1Span2Cap64p59_6_25))
              (.split 0 true
                (.leaf leaf_Hlawka330_advB1Span2Cap64p59_6_26)
                (.split 2 false
                  (.leaf leaf_Hlawka330_advB1Span2Cap64p59_6_27)
                  (.leaf leaf_Hlawka330_advB1Span2Cap64p59_6_28)))))
          (.split 1 false
            (.split 1 true
              (.split 0 false
                (.leaf leaf_Hlawka330_advB1Span2Cap64p59_6_29)
                (.leaf leaf_Hlawka330_advB1Span2Cap64p59_6_30))
              (.split 2 false
                (.leaf leaf_Hlawka330_advB1Span2Cap64p59_6_31)
                (.split 0 true
                  (.leaf leaf_Hlawka330_advB1Span2Cap64p59_6_32)
                  (.leaf leaf_Hlawka330_advB1Span2Cap64p59_6_33))))
            (.split 1 true
              (.split 2 false
                (.leaf leaf_Hlawka330_advB1Span2Cap64p59_6_34)
                (.split 0 true
                  (.leaf leaf_Hlawka330_advB1Span2Cap64p59_6_35)
                  (.leaf leaf_Hlawka330_advB1Span2Cap64p59_6_36)))
              (.split 2 false
                (.leaf leaf_Hlawka330_advB1Span2Cap64p59_6_37)
                (.split 0 true
                  (.leaf leaf_Hlawka330_advB1Span2Cap64p59_6_38)
                  (.leaf leaf_Hlawka330_advB1Span2Cap64p59_6_39))))))))

private def supportIndex_Hlawka330_advB1Span2Cap64p59_6 {n : ℕ} (start : ℕ) (h : start+n≤182)
    (j : Fin n) : Fin 182 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_Hlawka330_advB1Span2Cap64p59_6_through64 : ∀ j : Fin 64, ((model_Hlawka330_advB1Span2Cap64p59_6.support (supportIndex_Hlawka330_advB1Span2Cap64p59_6 0 (by decide) j)).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem support_Hlawka330_advB1Span2Cap64p59_6_through128 : ∀ j : Fin 64, ((model_Hlawka330_advB1Span2Cap64p59_6.support (supportIndex_Hlawka330_advB1Span2Cap64p59_6 64 (by decide) j)).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem support_Hlawka330_advB1Span2Cap64p59_6_through182 : ∀ j : Fin 54, ((model_Hlawka330_advB1Span2Cap64p59_6.support (supportIndex_Hlawka330_advB1Span2Cap64p59_6 128 (by decide) j)).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem support_Hlawka330_advB1Span2Cap64p59_6 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p59_6.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_Hlawka330_advB1Span2Cap64p59_6 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_Hlawka330_advB1Span2Cap64p59_6_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_Hlawka330_advB1Span2Cap64p59_6 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_Hlawka330_advB1Span2Cap64p59_6_through128 a
    rwa [hEq] at hValid
  by_cases ht182 : j.val<182
  · let a : Fin 54 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_Hlawka330_advB1Span2Cap64p59_6 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_Hlawka330_advB1Span2Cap64p59_6_through182 a
    rwa [hEq] at hValid
  omega

private theorem leaf_Hlawka330_advB1Span2Cap64p59_6_0_valid : leaf_Hlawka330_advB1Span2Cap64p59_6_0.Valid model_Hlawka330_advB1Span2Cap64p59_6 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p59_6) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p59_6_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p59_6_1_valid : leaf_Hlawka330_advB1Span2Cap64p59_6_1.Valid model_Hlawka330_advB1Span2Cap64p59_6 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p59_6) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p59_6_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p59_6_2_valid : leaf_Hlawka330_advB1Span2Cap64p59_6_2.Valid model_Hlawka330_advB1Span2Cap64p59_6 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p59_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true false).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p59_6_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p59_6_3_valid : leaf_Hlawka330_advB1Span2Cap64p59_6_3.Valid model_Hlawka330_advB1Span2Cap64p59_6 ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p59_6) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true false).bisect 1 false true).bisect 1 true false) leaf_Hlawka330_advB1Span2Cap64p59_6_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p59_6_4_valid : leaf_Hlawka330_advB1Span2Cap64p59_6_4.Valid model_Hlawka330_advB1Span2Cap64p59_6 (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p59_6) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 0 true false) leaf_Hlawka330_advB1Span2Cap64p59_6_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p59_6_5_valid : leaf_Hlawka330_advB1Span2Cap64p59_6_5.Valid model_Hlawka330_advB1Span2Cap64p59_6 (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p59_6) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p59_6_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p59_6_6_valid : leaf_Hlawka330_advB1Span2Cap64p59_6_6.Valid model_Hlawka330_advB1Span2Cap64p59_6 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p59_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true true).bisect 0 true false) leaf_Hlawka330_advB1Span2Cap64p59_6_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p59_6_7_valid : leaf_Hlawka330_advB1Span2Cap64p59_6_7.Valid model_Hlawka330_advB1Span2Cap64p59_6 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p59_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true true).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p59_6_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p59_6_8_valid : leaf_Hlawka330_advB1Span2Cap64p59_6_8.Valid model_Hlawka330_advB1Span2Cap64p59_6 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p59_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 2 true false) leaf_Hlawka330_advB1Span2Cap64p59_6_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p59_6_9_valid : leaf_Hlawka330_advB1Span2Cap64p59_6_9.Valid model_Hlawka330_advB1Span2Cap64p59_6 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p59_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p59_6_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p59_6_10_valid : leaf_Hlawka330_advB1Span2Cap64p59_6_10.Valid model_Hlawka330_advB1Span2Cap64p59_6 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p59_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false) leaf_Hlawka330_advB1Span2Cap64p59_6_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p59_6_11_valid : leaf_Hlawka330_advB1Span2Cap64p59_6_11.Valid model_Hlawka330_advB1Span2Cap64p59_6 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p59_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p59_6_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p59_6_12_valid : leaf_Hlawka330_advB1Span2Cap64p59_6_12.Valid model_Hlawka330_advB1Span2Cap64p59_6 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p59_6) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p59_6_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p59_6_13_valid : leaf_Hlawka330_advB1Span2Cap64p59_6_13.Valid model_Hlawka330_advB1Span2Cap64p59_6 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p59_6) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 1 true false) leaf_Hlawka330_advB1Span2Cap64p59_6_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p59_6_14_valid : leaf_Hlawka330_advB1Span2Cap64p59_6_14.Valid model_Hlawka330_advB1Span2Cap64p59_6 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p59_6) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p59_6_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p59_6_15_valid : leaf_Hlawka330_advB1Span2Cap64p59_6_15.Valid model_Hlawka330_advB1Span2Cap64p59_6 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p59_6) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p59_6_15 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p59_6_16_valid : leaf_Hlawka330_advB1Span2Cap64p59_6_16.Valid model_Hlawka330_advB1Span2Cap64p59_6 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p59_6) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 1 true false).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p59_6_16 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p59_6_17_valid : leaf_Hlawka330_advB1Span2Cap64p59_6_17.Valid model_Hlawka330_advB1Span2Cap64p59_6 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p59_6) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 1 true false).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p59_6_17 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p59_6_18_valid : leaf_Hlawka330_advB1Span2Cap64p59_6_18.Valid model_Hlawka330_advB1Span2Cap64p59_6 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p59_6) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p59_6_18 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p59_6_19_valid : leaf_Hlawka330_advB1Span2Cap64p59_6_19.Valid model_Hlawka330_advB1Span2Cap64p59_6 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p59_6) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 1 true false).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p59_6_19 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p59_6_20_valid : leaf_Hlawka330_advB1Span2Cap64p59_6_20.Valid model_Hlawka330_advB1Span2Cap64p59_6 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p59_6) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 1 true false).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p59_6_20 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p59_6_21_valid : leaf_Hlawka330_advB1Span2Cap64p59_6_21.Valid model_Hlawka330_advB1Span2Cap64p59_6 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p59_6) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 0 true false) leaf_Hlawka330_advB1Span2Cap64p59_6_21 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p59_6_22_valid : leaf_Hlawka330_advB1Span2Cap64p59_6_22.Valid model_Hlawka330_advB1Span2Cap64p59_6 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p59_6) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p59_6_22 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p59_6_23_valid : leaf_Hlawka330_advB1Span2Cap64p59_6_23.Valid model_Hlawka330_advB1Span2Cap64p59_6 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p59_6) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p59_6_23 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p59_6_24_valid : leaf_Hlawka330_advB1Span2Cap64p59_6_24.Valid model_Hlawka330_advB1Span2Cap64p59_6 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p59_6) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 2 true false) leaf_Hlawka330_advB1Span2Cap64p59_6_24 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p59_6_25_valid : leaf_Hlawka330_advB1Span2Cap64p59_6_25.Valid model_Hlawka330_advB1Span2Cap64p59_6 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p59_6) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p59_6_25 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p59_6_26_valid : leaf_Hlawka330_advB1Span2Cap64p59_6_26.Valid model_Hlawka330_advB1Span2Cap64p59_6 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p59_6) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 true false) leaf_Hlawka330_advB1Span2Cap64p59_6_26 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p59_6_27_valid : leaf_Hlawka330_advB1Span2Cap64p59_6_27.Valid model_Hlawka330_advB1Span2Cap64p59_6 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p59_6) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false) leaf_Hlawka330_advB1Span2Cap64p59_6_27 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p59_6_28_valid : leaf_Hlawka330_advB1Span2Cap64p59_6_28.Valid model_Hlawka330_advB1Span2Cap64p59_6 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p59_6) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 false true) leaf_Hlawka330_advB1Span2Cap64p59_6_28 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p59_6_29_valid : leaf_Hlawka330_advB1Span2Cap64p59_6_29.Valid model_Hlawka330_advB1Span2Cap64p59_6 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p59_6) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false false).bisect 1 true false).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p59_6_29 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p59_6_30_valid : leaf_Hlawka330_advB1Span2Cap64p59_6_30.Valid model_Hlawka330_advB1Span2Cap64p59_6 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p59_6) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false false).bisect 1 true false).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p59_6_30 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p59_6_31_valid : leaf_Hlawka330_advB1Span2Cap64p59_6_31.Valid model_Hlawka330_advB1Span2Cap64p59_6 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false false).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p59_6) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false false).bisect 1 true true).bisect 2 false false) leaf_Hlawka330_advB1Span2Cap64p59_6_31 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p59_6_32_valid : leaf_Hlawka330_advB1Span2Cap64p59_6_32.Valid model_Hlawka330_advB1Span2Cap64p59_6 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false false).bisect 1 true true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p59_6) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false false).bisect 1 true true).bisect 2 false true).bisect 0 true false) leaf_Hlawka330_advB1Span2Cap64p59_6_32 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p59_6_33_valid : leaf_Hlawka330_advB1Span2Cap64p59_6_33.Valid model_Hlawka330_advB1Span2Cap64p59_6 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false false).bisect 1 true true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p59_6) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false false).bisect 1 true true).bisect 2 false true).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p59_6_33 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p59_6_34_valid : leaf_Hlawka330_advB1Span2Cap64p59_6_34.Valid model_Hlawka330_advB1Span2Cap64p59_6 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false true).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p59_6) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false true).bisect 1 true false).bisect 2 false false) leaf_Hlawka330_advB1Span2Cap64p59_6_34 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p59_6_35_valid : leaf_Hlawka330_advB1Span2Cap64p59_6_35.Valid model_Hlawka330_advB1Span2Cap64p59_6 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p59_6) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true false) leaf_Hlawka330_advB1Span2Cap64p59_6_35 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p59_6_36_valid : leaf_Hlawka330_advB1Span2Cap64p59_6_36.Valid model_Hlawka330_advB1Span2Cap64p59_6 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p59_6) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p59_6_36 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p59_6_37_valid : leaf_Hlawka330_advB1Span2Cap64p59_6_37.Valid model_Hlawka330_advB1Span2Cap64p59_6 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p59_6) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 2 false false) leaf_Hlawka330_advB1Span2Cap64p59_6_37 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p59_6_38_valid : leaf_Hlawka330_advB1Span2Cap64p59_6_38.Valid model_Hlawka330_advB1Span2Cap64p59_6 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p59_6) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 0 true false) leaf_Hlawka330_advB1Span2Cap64p59_6_38 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p59_6_39_valid : leaf_Hlawka330_advB1Span2Cap64p59_6_39.Valid model_Hlawka330_advB1Span2Cap64p59_6 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p59_6) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p59_6_39 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p59_6 : tree_Hlawka330_advB1Span2Cap64p59_6.Valid model_Hlawka330_advB1Span2Cap64p59_6 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p59_6_0_valid,leaf_Hlawka330_advB1Span2Cap64p59_6_1_valid⟩,⟨⟨leaf_Hlawka330_advB1Span2Cap64p59_6_2_valid,⟨leaf_Hlawka330_advB1Span2Cap64p59_6_3_valid,⟨leaf_Hlawka330_advB1Span2Cap64p59_6_4_valid,leaf_Hlawka330_advB1Span2Cap64p59_6_5_valid⟩⟩⟩,⟨leaf_Hlawka330_advB1Span2Cap64p59_6_6_valid,leaf_Hlawka330_advB1Span2Cap64p59_6_7_valid⟩⟩⟩,⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p59_6_8_valid,leaf_Hlawka330_advB1Span2Cap64p59_6_9_valid⟩,⟨leaf_Hlawka330_advB1Span2Cap64p59_6_10_valid,leaf_Hlawka330_advB1Span2Cap64p59_6_11_valid⟩⟩,⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p59_6_12_valid,⟨leaf_Hlawka330_advB1Span2Cap64p59_6_13_valid,⟨leaf_Hlawka330_advB1Span2Cap64p59_6_14_valid,leaf_Hlawka330_advB1Span2Cap64p59_6_15_valid⟩⟩⟩,⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p59_6_16_valid,leaf_Hlawka330_advB1Span2Cap64p59_6_17_valid⟩,leaf_Hlawka330_advB1Span2Cap64p59_6_18_valid⟩,⟨⟨leaf_Hlawka330_advB1Span2Cap64p59_6_19_valid,leaf_Hlawka330_advB1Span2Cap64p59_6_20_valid⟩,⟨leaf_Hlawka330_advB1Span2Cap64p59_6_21_valid,leaf_Hlawka330_advB1Span2Cap64p59_6_22_valid⟩⟩⟩⟩,⟨⟨leaf_Hlawka330_advB1Span2Cap64p59_6_23_valid,⟨⟨leaf_Hlawka330_advB1Span2Cap64p59_6_24_valid,leaf_Hlawka330_advB1Span2Cap64p59_6_25_valid⟩,⟨leaf_Hlawka330_advB1Span2Cap64p59_6_26_valid,⟨leaf_Hlawka330_advB1Span2Cap64p59_6_27_valid,leaf_Hlawka330_advB1Span2Cap64p59_6_28_valid⟩⟩⟩⟩,⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p59_6_29_valid,leaf_Hlawka330_advB1Span2Cap64p59_6_30_valid⟩,⟨leaf_Hlawka330_advB1Span2Cap64p59_6_31_valid,⟨leaf_Hlawka330_advB1Span2Cap64p59_6_32_valid,leaf_Hlawka330_advB1Span2Cap64p59_6_33_valid⟩⟩⟩,⟨⟨leaf_Hlawka330_advB1Span2Cap64p59_6_34_valid,⟨leaf_Hlawka330_advB1Span2Cap64p59_6_35_valid,leaf_Hlawka330_advB1Span2Cap64p59_6_36_valid⟩⟩,⟨leaf_Hlawka330_advB1Span2Cap64p59_6_37_valid,⟨leaf_Hlawka330_advB1Span2Cap64p59_6_38_valid,leaf_Hlawka330_advB1Span2Cap64p59_6_39_valid⟩⟩⟩⟩⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p59_6 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,true,true],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p59_6.orders model_Hlawka330_advB1Span2Cap64p59_6.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p59_6,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p59_6.orders model_Hlawka330_advB1Span2Cap64p59_6.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p59_6.orders model_Hlawka330_advB1Span2Cap64p59_6.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p59_6.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p59_0_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p59_6_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p59_0_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p59_0_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p59_0_4_valid
    · exact cap_Hlawka330_advB1Span2Cap64p59_0_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p59_0_5_valid
    · exact cap_Hlawka330_advB1Span2Cap64p59_0_6_valid
    · exact cap_Hlawka330_advB1Span2Cap64p59_0_7_valid
    · exact cap_Hlawka330_advB1Span2Cap64p59_0_8_valid
    · exact cap_Hlawka330_advB1Span2Cap64p59_6_10_valid
    · exact cap_Hlawka330_advB1Span2Cap64p59_6_11_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p59_6.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p59_6.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p59_6,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p59_6.signs i (model_Hlawka330_advB1Span2Cap64p59_6.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p59_6 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p59_6,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p59_6 valid_Hlawka330_advB1Span2Cap64p59_6
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (67/20 : ℝ)≤p) (hb : p≤(17/5 : ℝ))
    (i : Fin 7) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 7 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,2,0]]]
    let S : Fin 7 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,true,true],![false,true,true]],![![true,true,true],![false,true,true],![false,true,false]],![![true,true,true],![false,true,true],![true,false,true]],![![true,true,true],![false,true,true],![true,false,false]],![![true,true,true],![false,true,true],![false,false,true]],![![true,true,true],![false,true,true],![false,false,false]],![![true,true,true],![false,true,true],![true,true,true]]]
    OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p59_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p59_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p59_2 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p59_3 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p59_4 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p59_5 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p59_6 p ha hb X h

#print axioms solution
